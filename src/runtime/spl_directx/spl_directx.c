#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#define SPL_DIRECTX_BUILDING_DLL 1
#define COBJMACROS
#define CINTERFACE
#define WIN32_LEAN_AND_MEAN
#define INITGUID

#include "spl_directx.h"

#include <windows.h>
#include <initguid.h>
#include <d3d11_1.h>
#include <d3d11_4.h>
#include <dxgi1_2.h>
#include <dxgi1_3.h>
#include <d3dcompiler.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* --------------------------------------------------------------------------
 * Constants & Internal Types
 * -------------------------------------------------------------------------- */

#define DX_INITIAL_HANDLE_CAP  256
#define DX_STAGING_CACHE_SLOTS 8
#define DX_RETIRED_ID_CACHE    256
#define DX_UPLOAD_MIN_BYTES    (4u * 1024u * 1024u)
#define DX_DXBC_MAGIC          0x43425844u /* 'DXBC' */

typedef enum DxHandleKind {
    DX_HANDLE_NONE = 0,
    DX_HANDLE_DEVICE = 1,
    DX_HANDLE_BUFFER = 2,
    DX_HANDLE_CS = 3,
    DX_HANDLE_SWAPCHAIN = 4,
    DX_HANDLE_FENCE = 5,
    DX_HANDLE_TS_QUERY = 6,
    DX_HANDLE_3D_BUFFER = 7,
    DX_HANDLE_3D_TEXTURE = 8,
    DX_HANDLE_3D_SAMPLER = 9,
    DX_HANDLE_3D_SHADER_PAIR = 10,
    DX_HANDLE_3D_PIPELINE = 11,
    DX_HANDLE_3D_RT = 12
} DxHandleKind;

typedef struct DxStagingSlot {
    ID3D11Buffer *buf;
    uint64_t byte_len;
    uint64_t last_tick;
} DxStagingSlot;

typedef struct DxDeviceState {
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    ID3D11DeviceContext1 *context1;
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    ID3D11Device5 *device5;
    ID3D11DeviceContext4 *context4;
    ID3D11Fence *idle_fence;
    HANDLE idle_fence_event;
    uint64_t idle_fence_val;
#endif
    int64_t identity;
    D3D_FEATURE_LEVEL feature_level;
    uint64_t dedicated_vram_bytes;
    char adapter_name[256];
    char driver_identity[256];
    ID3D11Buffer *cb0;
    DxStagingSlot staging_cache[DX_STAGING_CACHE_SLOTS];
    uint64_t tick;
    ID3D11Buffer *upload_buf;
    uint64_t upload_cap;
    uint64_t upload_cursor;
    int can_map_no_overwrite_srv;
    ID3D11ComputeShader *slots[SPL_DX_MAX_KERNEL_SLOTS];
    ID3D11ComputeShader *present_cs;
    ID3D11VertexShader *present_vs;
    ID3D11PixelShader *present_ps;
    int present_init_state; /* 0 = uninit, 1 = cs ready, 2 = vs/ps fallback, -1 = failed */
    int in_batch;
    int64_t handle;
} DxDeviceState;

typedef struct DxBufferState {
    int64_t dev_handle;
    ID3D11Buffer *buf;
    ID3D11UnorderedAccessView *uav;
    ID3D11ShaderResourceView *srv;
    uint64_t byte_len;
    uint64_t alloc_bytes;
} DxBufferState;

typedef struct DxComputeShaderState {
    int64_t dev_handle;
    ID3D11ComputeShader *cs;
} DxComputeShaderState;

typedef struct DxSwapchainState {
    int64_t dev_handle;
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    IDXGISwapChain *swapchain;
    IDXGISwapChain1 *swapchain1;
    HANDLE frame_waitable;
    UINT swapchain_flags;
    ID3D11RenderTargetView *rtv;
    ID3D11UnorderedAccessView *back_uav;
    ID3D11Texture2D *offscreen_tex;
    ID3D11UnorderedAccessView *offscreen_uav;
    int has_back_uav;
    int use_vs_ps;
    uint32_t w;
    uint32_t h;
    HWND hwnd;
} DxSwapchainState;

typedef struct DxHandleEntry {
    DxHandleKind kind;
    uint32_t gen;
    void *ptr;
} DxHandleEntry;

typedef struct DxSubmission {
    int64_t id;
    int phase;
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    ID3D11Query *event_query;
    struct DxSubmission *next;
} DxSubmission;

typedef struct DxFenceState {
    int64_t dev_handle;
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    ID3D11Query *event_query;
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    ID3D11Fence *d3d_fence;
    HANDLE fence_event;
    uint64_t fence_value;
#endif
    int signaled;
} DxFenceState;

typedef struct DxTimestampQueryState {
    int64_t dev_handle;
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    ID3D11Query *disjoint_query;
    ID3D11Query *t0_query;
    ID3D11Query *t1_query;
    int state; /* 0 = idle, 1 = begun, 2 = ended */
} DxTimestampQueryState;

typedef struct DxBytecodeCacheEntry {
    uint64_t hash;
    uint8_t *bytes;
    size_t len;
} DxBytecodeCacheEntry;

/* --------------------------------------------------------------------------
 * Dynamically Loaded System DLL Entrypoints (kernel32-only link)
 * -------------------------------------------------------------------------- */

typedef HRESULT(WINAPI *PFN_CREATE_DXGI_FACTORY1)(REFIID riid, void **ppFactory);

static INIT_ONCE g_runtime_once = INIT_ONCE_STATIC_INIT;
static int g_runtime_ok = 0;
static PFN_D3D11_CREATE_DEVICE g_D3D11CreateDevice = NULL;
static PFN_CREATE_DXGI_FACTORY1 g_CreateDXGIFactory1 = NULL;

static INIT_ONCE g_compiler_once = INIT_ONCE_STATIC_INIT;
static int g_compiler_ok = 0;
static pD3DCompile g_D3DCompile = NULL;

/* --------------------------------------------------------------------------
 * Global State & Locking
 * -------------------------------------------------------------------------- */

static INIT_ONCE g_lock_once = INIT_ONCE_STATIC_INIT;
static CRITICAL_SECTION g_lock;
static char g_last_error[2048] = "";

static DxHandleEntry *g_handles = NULL;
static uint32_t g_handles_cap = 0;
static uint32_t g_next_gen = 1;

static DxSubmission *g_submissions = NULL;
static int64_t g_next_sub_id = 1;
static int64_t g_retired_sub_ids[DX_RETIRED_ID_CACHE];
static uint32_t g_retired_sub_cursor = 0;

static DxBytecodeCacheEntry *g_bc_cache = NULL;
static size_t g_bc_cache_count = 0;
static size_t g_bc_cache_cap = 0;

static BOOL CALLBACK dx_init_lock_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    InitializeCriticalSection(&g_lock);
    return TRUE;
}

static int dx_enter(void) {
    if (!InitOnceExecuteOnce(&g_lock_once, dx_init_lock_cb, NULL, NULL)) return 0;
    EnterCriticalSection(&g_lock);
    return 1;
}

static void dx_leave(void) {
    LeaveCriticalSection(&g_lock);
}

static void dx_set_error(const char *fmt, ...) {
    va_list ap;
    if (!fmt || !fmt[0]) {
        g_last_error[0] = '\0';
        return;
    }
    va_start(ap, fmt);
    vsnprintf(g_last_error, sizeof(g_last_error), fmt, ap);
    va_end(ap);
    g_last_error[sizeof(g_last_error) - 1] = '\0';
}

static BOOL CALLBACK dx_load_runtime_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    HMODULE d3d11_mod;
    HMODULE dxgi_mod;
    FARPROC fp_d3d11;
    FARPROC fp_dxgi;
    (void)once;
    (void)param;
    (void)ctx;

    d3d11_mod = LoadLibraryExW(L"d3d11.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!d3d11_mod) return FALSE;
    dxgi_mod = LoadLibraryExW(L"dxgi.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dxgi_mod) {
        FreeLibrary(d3d11_mod);
        return FALSE;
    }
    fp_d3d11 = GetProcAddress(d3d11_mod, "D3D11CreateDevice");
    fp_dxgi = GetProcAddress(dxgi_mod, "CreateDXGIFactory1");
    if (!fp_d3d11 || !fp_dxgi) {
        FreeLibrary(dxgi_mod);
        FreeLibrary(d3d11_mod);
        return FALSE;
    }
    _Static_assert(sizeof(fp_d3d11) == sizeof(g_D3D11CreateDevice), "D3D11CreateDevice ptr size");
    _Static_assert(sizeof(fp_dxgi) == sizeof(g_CreateDXGIFactory1), "CreateDXGIFactory1 ptr size");
    memcpy(&g_D3D11CreateDevice, &fp_d3d11, sizeof(fp_d3d11));
    memcpy(&g_CreateDXGIFactory1, &fp_dxgi, sizeof(fp_dxgi));
    g_runtime_ok = 1;
    return TRUE;
}

static int dx_ensure_runtime(void) {
    if (!InitOnceExecuteOnce(&g_runtime_once, dx_load_runtime_cb, NULL, NULL) || !g_runtime_ok) {
        dx_set_error("failed to load d3d11.dll or dxgi.dll from System32");
        return 0;
    }
    return 1;
}

static BOOL CALLBACK dx_load_compiler_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    HMODULE comp_mod;
    FARPROC fp_compile;
    (void)once;
    (void)param;
    (void)ctx;

    comp_mod = LoadLibraryExW(L"d3dcompiler_47.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!comp_mod) return FALSE;
    fp_compile = GetProcAddress(comp_mod, "D3DCompile");
    if (!fp_compile) {
        FreeLibrary(comp_mod);
        return FALSE;
    }
    _Static_assert(sizeof(fp_compile) == sizeof(g_D3DCompile), "D3DCompile ptr size");
    memcpy(&g_D3DCompile, &fp_compile, sizeof(fp_compile));
    g_compiler_ok = 1;
    return TRUE;
}

static int dx_ensure_compiler(void) {
    if (!InitOnceExecuteOnce(&g_compiler_once, dx_load_compiler_cb, NULL, NULL) || !g_compiler_ok) {
        dx_set_error("failed to load d3dcompiler_47.dll from System32");
        return 0;
    }
    return 1;
}

/* --------------------------------------------------------------------------
 * Handle Table Helpers (callers hold g_lock)
 * -------------------------------------------------------------------------- */

static int64_t dx_handle_alloc_locked(DxHandleKind kind, void *ptr) {
    uint32_t i;
    if (!ptr || kind == DX_HANDLE_NONE) return 0;
    if (!g_handles) {
        g_handles = (DxHandleEntry *)calloc(DX_INITIAL_HANDLE_CAP, sizeof(DxHandleEntry));
        if (!g_handles) return 0;
        g_handles_cap = DX_INITIAL_HANDLE_CAP;
    }
    for (i = 0; i < g_handles_cap; i++) {
        if (g_handles[i].kind == DX_HANDLE_NONE) {
            uint32_t gen = g_next_gen++;
            if (g_next_gen == 0 || g_next_gen > 0x7FFFFFFFu) g_next_gen = 1;
            g_handles[i].kind = kind;
            g_handles[i].gen = gen;
            g_handles[i].ptr = ptr;
            return ((int64_t)gen << 32) | (int64_t)(i + 1u);
        }
    }
    {
        uint32_t new_cap = g_handles_cap * 2u;
        DxHandleEntry *grown;
        uint32_t gen;
        if (new_cap < g_handles_cap) return 0;
        grown = (DxHandleEntry *)realloc(g_handles, (size_t)new_cap * sizeof(DxHandleEntry));
        if (!grown) return 0;
        memset(grown + g_handles_cap, 0, (size_t)(new_cap - g_handles_cap) * sizeof(DxHandleEntry));
        g_handles = grown;
        i = g_handles_cap;
        g_handles_cap = new_cap;
        gen = g_next_gen++;
        if (g_next_gen == 0 || g_next_gen > 0x7FFFFFFFu) g_next_gen = 1;
        g_handles[i].kind = kind;
        g_handles[i].gen = gen;
        g_handles[i].ptr = ptr;
        return ((int64_t)gen << 32) | (int64_t)(i + 1u);
    }
}

static void *dx_handle_get_locked(int64_t handle, DxHandleKind kind) {
    uint64_t u;
    uint32_t idx;
    uint32_t gen;
    if (handle <= 0 || !g_handles) return NULL;
    u = (uint64_t)handle;
    idx = (uint32_t)(u & 0xFFFFFFFFULL);
    if (idx == 0) return NULL;
    idx -= 1u;
    gen = (uint32_t)(u >> 32);
    if (idx >= g_handles_cap) return NULL;
    if (g_handles[idx].kind != kind || g_handles[idx].gen != gen) return NULL;
    return g_handles[idx].ptr;
}

static void *dx_handle_free_locked(int64_t handle, DxHandleKind kind) {
    uint64_t u;
    uint32_t idx;
    uint32_t gen;
    void *ptr;
    if (handle <= 0 || !g_handles) return NULL;
    u = (uint64_t)handle;
    idx = (uint32_t)(u & 0xFFFFFFFFULL);
    if (idx == 0) return NULL;
    idx -= 1u;
    gen = (uint32_t)(u >> 32);
    if (idx >= g_handles_cap) return NULL;
    if (g_handles[idx].kind != kind || g_handles[idx].gen != gen) return NULL;
    ptr = g_handles[idx].ptr;
    g_handles[idx].kind = DX_HANDLE_NONE;
    g_handles[idx].gen = 0;
    g_handles[idx].ptr = NULL;
    return ptr;
}

/* --------------------------------------------------------------------------
 * Adapter Filtering & FNV-1a-64 Identity (identical to runtime_directx_core.c)
 * -------------------------------------------------------------------------- */

static int dx_is_warp_or_software(const DXGI_ADAPTER_DESC1 *desc1) {
    if (!desc1) return 1;
    if (desc1->Flags & DXGI_ADAPTER_FLAG_SOFTWARE) return 1;
    if (desc1->VendorId == 0x1414u && (desc1->DeviceId == 0x008cu || desc1->DeviceId == 0x008du)) {
        return 1;
    }
    return 0;
}

static uint64_t dx_id_hash_u32(uint64_t hash, uint32_t value) {
    hash ^= value;
    return hash * UINT64_C(1099511628211);
}

static int64_t dx_adapter_identity_from_device(ID3D11Device *device) {
    IDXGIDevice *dxgi_device = NULL;
    IDXGIAdapter *adapter = NULL;
    DXGI_ADAPTER_DESC desc;
    uint64_t hash = UINT64_C(1469598103934665603);
    HRESULT hr;

    memset(&desc, 0, sizeof(desc));
    hr = ID3D11Device_QueryInterface(device, &IID_IDXGIDevice, (void **)&dxgi_device);
    if (FAILED(hr) || !dxgi_device) goto fail;
    hr = IDXGIDevice_GetAdapter(dxgi_device, &adapter);
    if (FAILED(hr) || !adapter) goto fail;
    hr = IDXGIAdapter_GetDesc(adapter, &desc);
    if (FAILED(hr)) goto fail;

    if (desc.VendorId == 0x1414u && (desc.DeviceId == 0x008cu || desc.DeviceId == 0x008du)) goto fail;

    hash = dx_id_hash_u32(hash, desc.VendorId);
    hash = dx_id_hash_u32(hash, desc.DeviceId);
    hash = dx_id_hash_u32(hash, desc.SubSysId);
    hash = dx_id_hash_u32(hash, desc.Revision);
    hash = dx_id_hash_u32(hash, desc.AdapterLuid.LowPart);
    hash = dx_id_hash_u32(hash, (uint32_t)desc.AdapterLuid.HighPart);
    hash &= ((uint64_t)INT64_MAX >> 3);
    if (hash == 0) hash = 1;

    IDXGIAdapter_Release(adapter);
    IDXGIDevice_Release(dxgi_device);
    return (int64_t)hash;

fail:
    if (adapter) IDXGIAdapter_Release(adapter);
    if (dxgi_device) IDXGIDevice_Release(dxgi_device);
    return 0;
}

static IDXGIAdapter1 *dx_find_hardware_adapter(int64_t target_idx, int64_t *out_count) {
    IDXGIFactory1 *factory = NULL;
    IDXGIAdapter1 *found = NULL;
    UINT raw_idx = 0;
    int64_t hw_idx = 0;
    HRESULT hr;

    if (out_count) *out_count = 0;
    if (!dx_ensure_runtime()) return NULL;

    hr = g_CreateDXGIFactory1(&IID_IDXGIFactory1, (void **)&factory);
    if (FAILED(hr) || !factory) {
        dx_set_error("CreateDXGIFactory1 failed: 0x%08lx", (unsigned long)hr);
        return NULL;
    }

    for (;;) {
        IDXGIAdapter1 *adapter = NULL;
        DXGI_ADAPTER_DESC1 desc1;
        hr = IDXGIFactory1_EnumAdapters1(factory, raw_idx++, &adapter);
        if (hr == DXGI_ERROR_NOT_FOUND) break;
        if (FAILED(hr) || !adapter) break;
        memset(&desc1, 0, sizeof(desc1));
        if (SUCCEEDED(IDXGIAdapter1_GetDesc1(adapter, &desc1)) && !dx_is_warp_or_software(&desc1)) {
            if (target_idx >= 0 && hw_idx == target_idx && !found) {
                found = adapter;
                hw_idx++;
                continue;
            }
            hw_idx++;
        }
        IDXGIAdapter1_Release(adapter);
    }

    IDXGIFactory1_Release(factory);
    if (out_count) *out_count = hw_idx;
    return found;
}

/* --------------------------------------------------------------------------
 * Shader Bytecode Cache (FNV-1a-64, In-Memory + %TEMP%\spl_dx_bc_cache)
 * -------------------------------------------------------------------------- */

static uint64_t dx_fnv1a64_bytes(uint64_t h, const uint8_t *p, size_t n) {
    size_t i;
    for (i = 0; i < n; i++) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static uint64_t dx_shader_cache_key(const char *hlsl, size_t hlsl_len,
                                    const char *entry, size_t entry_len,
                                    const char *target) {
    uint64_t h = UINT64_C(14695981039346656037);
    const uint8_t sep = 0xFFu;
    h = dx_fnv1a64_bytes(h, (const uint8_t *)hlsl, hlsl_len);
    h = dx_fnv1a64_bytes(h, &sep, 1);
    h = dx_fnv1a64_bytes(h, (const uint8_t *)entry, entry_len);
    h = dx_fnv1a64_bytes(h, &sep, 1);
    h = dx_fnv1a64_bytes(h, (const uint8_t *)target, strlen(target));
    return h;
}

static const DxBytecodeCacheEntry *dx_bc_mem_lookup_locked(uint64_t key) {
    size_t i;
    for (i = 0; i < g_bc_cache_count; i++) {
        if (g_bc_cache[i].hash == key) return &g_bc_cache[i];
    }
    return NULL;
}

static int dx_bc_mem_insert_locked(uint64_t key, const uint8_t *bytes, size_t len) {
    uint8_t *copy;
    if (dx_bc_mem_lookup_locked(key)) return 1;
    if (g_bc_cache_count == g_bc_cache_cap) {
        size_t new_cap = g_bc_cache_cap ? g_bc_cache_cap * 2 : 32;
        DxBytecodeCacheEntry *grown = (DxBytecodeCacheEntry *)realloc(
            g_bc_cache, new_cap * sizeof(DxBytecodeCacheEntry));
        if (!grown) return 0;
        g_bc_cache = grown;
        g_bc_cache_cap = new_cap;
    }
    copy = (uint8_t *)malloc(len);
    if (!copy) return 0;
    memcpy(copy, bytes, len);
    g_bc_cache[g_bc_cache_count].hash = key;
    g_bc_cache[g_bc_cache_count].bytes = copy;
    g_bc_cache[g_bc_cache_count].len = len;
    g_bc_cache_count++;
    return 1;
}

static int dx_bc_disk_dir(wchar_t *out_dir, size_t cap) {
    DWORD n = GetTempPathW((DWORD)cap, out_dir);
    size_t len;
    if (n == 0 || n >= cap) return 0;
    len = wcslen(out_dir);
    if (len + 18 >= cap) return 0;
    if (len > 0 && out_dir[len - 1] != L'\\' && out_dir[len - 1] != L'/') {
        out_dir[len++] = L'\\';
        out_dir[len] = L'\0';
    }
    wcscpy(out_dir + len, L"spl_dx_bc_cache");
    if (!CreateDirectoryW(out_dir, NULL)) {
        if (GetLastError() != ERROR_ALREADY_EXISTS) return 0;
    }
    return 1;
}

static int dx_bc_disk_load(uint64_t key, uint8_t **out_bytes, size_t *out_len) {
    wchar_t dir[MAX_PATH];
    wchar_t path[MAX_PATH];
    HANDLE f;
    LARGE_INTEGER sz;
    uint8_t *buf;
    DWORD read_bytes = 0;
    uint32_t magic = 0;

    *out_bytes = NULL;
    *out_len = 0;
    if (!dx_bc_disk_dir(dir, MAX_PATH)) return 0;
    _snwprintf(path, MAX_PATH, L"%ls\\%016llx.dxbc", dir, (unsigned long long)key);
    path[MAX_PATH - 1] = L'\0';

    f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (f == INVALID_HANDLE_VALUE) return 0;
    if (!GetFileSizeEx(f, &sz) || sz.QuadPart < 32 || sz.QuadPart > 16 * 1024 * 1024) {
        CloseHandle(f);
        return 0;
    }
    buf = (uint8_t *)malloc((size_t)sz.QuadPart);
    if (!buf) {
        CloseHandle(f);
        return 0;
    }
    if (!ReadFile(f, buf, (DWORD)sz.QuadPart, &read_bytes, NULL) || read_bytes != (DWORD)sz.QuadPart) {
        free(buf);
        CloseHandle(f);
        return 0;
    }
    CloseHandle(f);
    memcpy(&magic, buf, sizeof(magic));
    if (magic != DX_DXBC_MAGIC) {
        free(buf);
        return 0;
    }
    *out_bytes = buf;
    *out_len = (size_t)read_bytes;
    return 1;
}

static void dx_bc_disk_store(uint64_t key, const uint8_t *bytes, size_t len) {
    wchar_t dir[MAX_PATH];
    wchar_t tmp_path[MAX_PATH];
    wchar_t dst_path[MAX_PATH];
    HANDLE f;
    DWORD written = 0;

    if (!bytes || len < 32 || len > 16 * 1024 * 1024) return;
    if (!dx_bc_disk_dir(dir, MAX_PATH)) return;
    _snwprintf(dst_path, MAX_PATH, L"%ls\\%016llx.dxbc", dir, (unsigned long long)key);
    dst_path[MAX_PATH - 1] = L'\0';
    _snwprintf(tmp_path, MAX_PATH, L"%ls\\%016llx.dxbc.tmp.%lu.%lu",
               dir, (unsigned long long)key,
               (unsigned long)GetCurrentProcessId(),
               (unsigned long)GetCurrentThreadId());
    tmp_path[MAX_PATH - 1] = L'\0';

    f = CreateFileW(tmp_path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (f == INVALID_HANDLE_VALUE) return;
    if (WriteFile(f, bytes, (DWORD)len, &written, NULL) && written == (DWORD)len) {
        CloseHandle(f);
        if (!MoveFileExW(tmp_path, dst_path, MOVEFILE_REPLACE_EXISTING)) {
            DeleteFileW(tmp_path);
        }
    } else {
        CloseHandle(f);
        DeleteFileW(tmp_path);
    }
}

static int dx_compile_hlsl_cached(const char *hlsl, size_t hlsl_len,
                                  const char *entry, size_t entry_len,
                                  const char *target,
                                  uint8_t **out_bc, size_t *out_len) {
    uint64_t key;
    const DxBytecodeCacheEntry *hit;
    uint8_t *disk_bytes = NULL;
    size_t disk_len = 0;
    char entry_buf[256];
    ID3DBlob *code = NULL;
    ID3DBlob *errs = NULL;
    HRESULT hr;
    const void *ptr;
    SIZE_T sz;

    *out_bc = NULL;
    *out_len = 0;
    if (!hlsl || hlsl_len == 0 || !entry || entry_len == 0 || entry_len >= sizeof(entry_buf) || !target) {
        dx_set_error("invalid HLSL source or entry name");
        return 0;
    }

    key = dx_shader_cache_key(hlsl, hlsl_len, entry, entry_len, target);
    hit = dx_bc_mem_lookup_locked(key);
    if (hit) {
        *out_bc = (uint8_t *)malloc(hit->len);
        if (!*out_bc) return 0;
        memcpy(*out_bc, hit->bytes, hit->len);
        *out_len = hit->len;
        return 1;
    }

    if (dx_bc_disk_load(key, &disk_bytes, &disk_len)) {
        dx_bc_mem_insert_locked(key, disk_bytes, disk_len);
        *out_bc = disk_bytes;
        *out_len = disk_len;
        return 1;
    }

    if (!dx_ensure_compiler()) return 0;

    memcpy(entry_buf, entry, entry_len);
    entry_buf[entry_len] = '\0';

    hr = g_D3DCompile(hlsl, hlsl_len, "spl_dx.hlsl", NULL, NULL,
                      entry_buf, target, D3DCOMPILE_OPTIMIZATION_LEVEL3, 0,
                      &code, &errs);
    if (FAILED(hr) || !code) {
        if (errs) {
            const char *msg = (const char *)ID3D10Blob_GetBufferPointer(errs);
            dx_set_error("D3DCompile(%s) failed (0x%08lx): %s",
                         entry_buf, (unsigned long)hr, msg ? msg : "unknown");
            ID3D10Blob_Release(errs);
        } else {
            dx_set_error("D3DCompile(%s) failed: 0x%08lx", entry_buf, (unsigned long)hr);
        }
        if (code) ID3D10Blob_Release(code);
        return 0;
    }
    if (errs) ID3D10Blob_Release(errs);

    ptr = ID3D10Blob_GetBufferPointer(code);
    sz = ID3D10Blob_GetBufferSize(code);
    if (!ptr || sz == 0) {
        ID3D10Blob_Release(code);
        dx_set_error("D3DCompile produced empty bytecode");
        return 0;
    }

    *out_bc = (uint8_t *)malloc((size_t)sz);
    if (!*out_bc) {
        ID3D10Blob_Release(code);
        return 0;
    }
    memcpy(*out_bc, ptr, (size_t)sz);
    *out_len = (size_t)sz;
    ID3D10Blob_Release(code);

    dx_bc_mem_insert_locked(key, *out_bc, *out_len);
    dx_bc_disk_store(key, *out_bc, *out_len);
    return 1;
}

/* --------------------------------------------------------------------------
 * Device Resource & Staging Helpers
 * -------------------------------------------------------------------------- */

static int dx_update_cb0_data(DxDeviceState *dev, const void *data, size_t byte_len) {
    D3D11_MAPPED_SUBRESOURCE mapped;
    HRESULT hr;
    size_t padded;

    if (!dev || !dev->cb0 || !dev->context) return 0;
    if (byte_len > SPL_DX_CBUF_MAX_BYTES) {
        dx_set_error("constant buffer size %zu exceeds 4096 bytes", byte_len);
        return 0;
    }
    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(dev->context, (ID3D11Resource *)dev->cb0,
                                 0, D3D11_MAP_WRITE_DISCARD, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) {
        dx_set_error("Map(cb0) failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }
    padded = (byte_len + 15u) & ~(size_t)15u;
    if (padded == 0) padded = 16u;
    if (padded > SPL_DX_CBUF_MAX_BYTES) padded = SPL_DX_CBUF_MAX_BYTES;
    if (data && byte_len > 0) {
        memcpy(mapped.pData, data, byte_len);
    }
    if (padded > byte_len) {
        memset((uint8_t *)mapped.pData + byte_len, 0, padded - byte_len);
    }
    ID3D11DeviceContext_Unmap(dev->context, (ID3D11Resource *)dev->cb0, 0);
    return 1;
}

static int dx_update_cb0(DxDeviceState *dev, const void *data, size_t byte_len) {
    if (!dx_update_cb0_data(dev, data, byte_len)) return 0;
    ID3D11DeviceContext_CSSetConstantBuffers(dev->context, 0, 1, &dev->cb0);
    return 1;
}

static ID3D11Buffer *dx_acquire_staging_read_buf(DxDeviceState *dev, uint64_t byte_len) {
    int i;
    int empty_idx = -1;
    int lru_idx = 0;
    int best_bucket = -1;
    uint64_t best_bucket_size = UINT64_MAX;
    uint64_t min_tick = UINT64_MAX;
    D3D11_BUFFER_DESC desc;
    ID3D11Buffer *buf = NULL;
    HRESULT hr;

    for (i = 0; i < DX_STAGING_CACHE_SLOTS; i++) {
        if (dev->staging_cache[i].buf && dev->staging_cache[i].byte_len == byte_len) {
            dev->staging_cache[i].last_tick = ++dev->tick;
            return dev->staging_cache[i].buf;
        }
        if (dev->staging_cache[i].buf &&
            dev->staging_cache[i].byte_len >= byte_len &&
            dev->staging_cache[i].byte_len <= byte_len * 2u &&
            dev->staging_cache[i].byte_len < best_bucket_size) {
            best_bucket = i;
            best_bucket_size = dev->staging_cache[i].byte_len;
        }
        if (!dev->staging_cache[i].buf && empty_idx < 0) {
            empty_idx = i;
        }
        if (dev->staging_cache[i].buf && dev->staging_cache[i].last_tick < min_tick) {
            min_tick = dev->staging_cache[i].last_tick;
            lru_idx = i;
        }
    }

    if (best_bucket >= 0) {
        dev->staging_cache[best_bucket].last_tick = ++dev->tick;
        return dev->staging_cache[best_bucket].buf;
    }

    memset(&desc, 0, sizeof(desc));
    desc.ByteWidth = (UINT)byte_len;
    desc.Usage = D3D11_USAGE_STAGING;
    desc.BindFlags = 0;
    desc.CPUAccessFlags = D3D11_CPU_ACCESS_READ;
    desc.MiscFlags = 0;
    desc.StructureByteStride = 0;
    hr = ID3D11Device_CreateBuffer(dev->device, &desc, NULL, &buf);
    if (FAILED(hr) || !buf) {
        dx_set_error("CreateBuffer(staging read, %llu) failed: 0x%08lx",
                     (unsigned long long)byte_len, (unsigned long)hr);
        return NULL;
    }

    {
        int slot = (empty_idx >= 0) ? empty_idx : lru_idx;
        if (dev->staging_cache[slot].buf) {
            ID3D11Buffer_Release(dev->staging_cache[slot].buf);
        }
        dev->staging_cache[slot].buf = buf;
        dev->staging_cache[slot].byte_len = byte_len;
        dev->staging_cache[slot].last_tick = ++dev->tick;
    }
    return buf;
}

static ID3D11Buffer *dx_acquire_upload_buf(DxDeviceState *dev, uint64_t needed_bytes) {
    uint64_t cap;
    D3D11_BUFFER_DESC desc;
    ID3D11Buffer *buf = NULL;
    HRESULT hr;

    if (needed_bytes == 0) needed_bytes = 4;
    if (dev->upload_buf && dev->upload_cap >= needed_bytes) {
        return dev->upload_buf;
    }
    cap = dev->upload_cap ? dev->upload_cap : DX_UPLOAD_MIN_BYTES;
    while (cap < needed_bytes) {
        if (cap > (UINT32_MAX / 2u)) {
            cap = needed_bytes;
            break;
        }
        cap *= 2u;
    }
    cap = (cap + 3u) & ~(uint64_t)3u;
    if (cap > UINT32_MAX) {
        dx_set_error("upload buffer size overflow");
        return NULL;
    }

    memset(&desc, 0, sizeof(desc));
    desc.ByteWidth = (UINT)cap;
    desc.Usage = D3D11_USAGE_DYNAMIC;
    desc.BindFlags = D3D11_BIND_SHADER_RESOURCE;
    desc.CPUAccessFlags = D3D11_CPU_ACCESS_WRITE;
    desc.MiscFlags = D3D11_RESOURCE_MISC_BUFFER_STRUCTURED;
    desc.StructureByteStride = 4;
    hr = ID3D11Device_CreateBuffer(dev->device, &desc, NULL, &buf);
    if (FAILED(hr) || !buf) {
        dx_set_error("CreateBuffer(dynamic upload, %llu) failed: 0x%08lx",
                     (unsigned long long)cap, (unsigned long)hr);
        return NULL;
    }
    if (dev->upload_buf) ID3D11Buffer_Release(dev->upload_buf);
    dev->upload_buf = buf;
    dev->upload_cap = cap;
    dev->upload_cursor = 0;
    return buf;
}

static void dx_unbind_cs_uav_srv(ID3D11DeviceContext *ctx) {
    ID3D11UnorderedAccessView *null_uav[1] = { NULL };
    ID3D11ShaderResourceView *null_srvs[2] = { NULL, NULL };
    ID3D11DeviceContext_CSSetUnorderedAccessViews(ctx, 0, 1, null_uav, NULL);
    ID3D11DeviceContext_CSSetShaderResources(ctx, 0, 2, null_srvs);
}

static void dx_device_release_resources(DxDeviceState *dev) {
    int i;
    if (!dev) return;
    for (i = 0; i < SPL_DX_MAX_KERNEL_SLOTS; i++) {
        if (dev->slots[i]) {
            ID3D11ComputeShader_Release(dev->slots[i]);
            dev->slots[i] = NULL;
        }
    }
    for (i = 0; i < DX_STAGING_CACHE_SLOTS; i++) {
        if (dev->staging_cache[i].buf) {
            ID3D11Buffer_Release(dev->staging_cache[i].buf);
            dev->staging_cache[i].buf = NULL;
            dev->staging_cache[i].byte_len = 0;
        }
    }
    if (dev->upload_buf) {
        ID3D11Buffer_Release(dev->upload_buf);
        dev->upload_buf = NULL;
        dev->upload_cap = 0;
        dev->upload_cursor = 0;
    }
    if (dev->cb0) {
        ID3D11Buffer_Release(dev->cb0);
        dev->cb0 = NULL;
    }
    if (dev->present_cs) {
        ID3D11ComputeShader_Release(dev->present_cs);
        dev->present_cs = NULL;
    }
    if (dev->present_vs) {
        ID3D11VertexShader_Release(dev->present_vs);
        dev->present_vs = NULL;
    }
    if (dev->present_ps) {
        ID3D11PixelShader_Release(dev->present_ps);
        dev->present_ps = NULL;
    }
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    if (dev->idle_fence_event) {
        CloseHandle(dev->idle_fence_event);
        dev->idle_fence_event = NULL;
    }
    if (dev->idle_fence) {
        ID3D11Fence_Release(dev->idle_fence);
        dev->idle_fence = NULL;
    }
    if (dev->context4) {
        ID3D11DeviceContext4_Release(dev->context4);
        dev->context4 = NULL;
    }
    if (dev->device5) {
        ID3D11Device5_Release(dev->device5);
        dev->device5 = NULL;
    }
#endif
    if (dev->context1) {
        ID3D11DeviceContext1_Release(dev->context1);
        dev->context1 = NULL;
    }
    if (dev->context) {
        ID3D11DeviceContext_Release(dev->context);
        dev->context = NULL;
    }
    if (dev->device) {
        ID3D11Device_Release(dev->device);
        dev->device = NULL;
    }
}

/* --------------------------------------------------------------------------
 * Submission Helpers (callers hold g_lock)
 * -------------------------------------------------------------------------- */

static DxSubmission *dx_sub_find_locked(int64_t sub_id) {
    DxSubmission *cur = g_submissions;
    while (cur) {
        if (cur->id == sub_id) return cur;
        cur = cur->next;
    }
    return NULL;
}

static int dx_sub_was_retired_locked(int64_t sub_id) {
    uint32_t i;
    for (i = 0; i < DX_RETIRED_ID_CACHE; i++) {
        if (g_retired_sub_ids[i] == sub_id) return 1;
    }
    return 0;
}

static void dx_sub_note_retired_locked(int64_t sub_id) {
    g_retired_sub_ids[g_retired_sub_cursor++ % DX_RETIRED_ID_CACHE] = sub_id;
}

static void dx_sub_free_locked(DxSubmission *sub) {
    DxSubmission **link = &g_submissions;
    while (*link && *link != sub) link = &(*link)->next;
    if (*link == sub) *link = sub->next;
    if (sub->event_query) ID3D11Query_Release(sub->event_query);
    if (sub->context) ID3D11DeviceContext_Release(sub->context);
    if (sub->device) ID3D11Device_Release(sub->device);
    free(sub);
}

static int dx_sub_poll_locked(DxSubmission *sub) {
    HRESULT hr;
    if (!sub) return -1;
    if (sub->phase != SPL_DX_SUBMISSION_SUBMITTED) return sub->phase;
    if (!sub->event_query || !sub->context) return -1;
    hr = ID3D11DeviceContext_GetData(sub->context, (ID3D11Asynchronous *)sub->event_query,
                                     NULL, 0, D3D11_ASYNC_GETDATA_DONOTFLUSH);
    if (hr == S_FALSE) return SPL_DX_SUBMISSION_SUBMITTED;
    if (FAILED(hr)) {
        dx_set_error("GetData(event_query) failed: 0x%08lx", (unsigned long)hr);
        return -1;
    }
    sub->phase = SPL_DX_SUBMISSION_GPU_FINISHED;
    return sub->phase;
}

/* --------------------------------------------------------------------------
 * Swapchain Present Shader & Target Helpers
 * -------------------------------------------------------------------------- */

static const char g_present_cs_hlsl[] =
    "cbuffer PresentCB : register(b0) {\n"
    "    uint src_w;\n"
    "    uint src_h;\n"
    "    uint dst_w;\n"
    "    uint dst_h;\n"
    "};\n"
    "StructuredBuffer<uint> src_fb : register(t0);\n"
    "RWTexture2D<unorm float4> dst_tex : register(u0);\n"
    "[numthreads(8, 8, 1)]\n"
    "void cs_present(uint3 tid : SV_DispatchThreadID) {\n"
    "    if (tid.x >= dst_w || tid.y >= dst_h || tid.x >= src_w || tid.y >= src_h) return;\n"
    "    uint p = src_fb[tid.y * src_w + tid.x];\n"
    "    float b = (float)(p & 0xFFu) / 255.0;\n"
    "    float g = (float)((p >> 8) & 0xFFu) / 255.0;\n"
    "    float r = (float)((p >> 16) & 0xFFu) / 255.0;\n"
    "    float a = (float)((p >> 24) & 0xFFu) / 255.0;\n"
    "    dst_tex[tid.xy] = float4(r, g, b, a);\n"
    "}\n";

static const char g_present_vs_hlsl[] =
    "struct VSOut {\n"
    "    float4 pos : SV_Position;\n"
    "};\n"
    "VSOut vs_present(uint vid : SV_VertexID) {\n"
    "    VSOut o;\n"
    "    float2 uv = float2((vid << 1) & 2, vid & 2);\n"
    "    o.pos = float4(uv * float2(2.0, -2.0) + float2(-1.0, 1.0), 0.0, 1.0);\n"
    "    return o;\n"
    "}\n";

static const char g_present_ps_hlsl[] =
    "cbuffer PresentCB : register(b0) {\n"
    "    uint src_w;\n"
    "    uint src_h;\n"
    "    uint dst_w;\n"
    "    uint dst_h;\n"
    "};\n"
    "StructuredBuffer<uint> src_fb : register(t0);\n"
    "float4 ps_present(float4 pos : SV_Position) : SV_Target0 {\n"
    "    uint x = (uint)pos.x;\n"
    "    uint y = (uint)pos.y;\n"
    "    if (x >= src_w || y >= src_h) return float4(0.0, 0.0, 0.0, 1.0);\n"
    "    uint p = src_fb[y * src_w + x];\n"
    "    float b = (float)(p & 0xFFu) / 255.0;\n"
    "    float g = (float)((p >> 8) & 0xFFu) / 255.0;\n"
    "    float r = (float)((p >> 16) & 0xFFu) / 255.0;\n"
    "    float a = (float)((p >> 24) & 0xFFu) / 255.0;\n"
    "    return float4(r, g, b, a);\n"
    "}\n";

static int dx_ensure_present_shaders_locked(DxDeviceState *dev, int need_vs_ps) {
    uint8_t *bc = NULL;
    size_t bc_len = 0;
    HRESULT hr;

    if (!need_vs_ps && dev->present_cs) return 1;
    if (need_vs_ps && dev->present_vs && dev->present_ps) return 1;

    if (!need_vs_ps && !dev->present_cs) {
        if (dx_compile_hlsl_cached(g_present_cs_hlsl, sizeof(g_present_cs_hlsl) - 1,
                                   "cs_present", 10, "cs_5_0", &bc, &bc_len)) {
            hr = ID3D11Device_CreateComputeShader(dev->device, bc, bc_len, NULL, &dev->present_cs);
            free(bc);
            if (SUCCEEDED(hr) && dev->present_cs) return 1;
        }
    }

    if (!dev->present_vs) {
        if (!dx_compile_hlsl_cached(g_present_vs_hlsl, sizeof(g_present_vs_hlsl) - 1,
                                    "vs_present", 10, "vs_5_0", &bc, &bc_len)) {
            return 0;
        }
        hr = ID3D11Device_CreateVertexShader(dev->device, bc, bc_len, NULL, &dev->present_vs);
        free(bc);
        if (FAILED(hr) || !dev->present_vs) {
            dx_set_error("CreateVertexShader(present) failed: 0x%08lx", (unsigned long)hr);
            return 0;
        }
    }
    if (!dev->present_ps) {
        if (!dx_compile_hlsl_cached(g_present_ps_hlsl, sizeof(g_present_ps_hlsl) - 1,
                                    "ps_present", 10, "ps_5_0", &bc, &bc_len)) {
            return 0;
        }
        hr = ID3D11Device_CreatePixelShader(dev->device, bc, bc_len, NULL, &dev->present_ps);
        free(bc);
        if (FAILED(hr) || !dev->present_ps) {
            dx_set_error("CreatePixelShader(present) failed: 0x%08lx", (unsigned long)hr);
            return 0;
        }
    }
    return 1;
}

static void dx_swapchain_release_targets(DxSwapchainState *sc) {
    if (!sc) return;
    if (sc->back_uav) {
        ID3D11UnorderedAccessView_Release(sc->back_uav);
        sc->back_uav = NULL;
    }
    if (sc->rtv) {
        ID3D11RenderTargetView_Release(sc->rtv);
        sc->rtv = NULL;
    }
    if (sc->offscreen_uav) {
        ID3D11UnorderedAccessView_Release(sc->offscreen_uav);
        sc->offscreen_uav = NULL;
    }
    if (sc->offscreen_tex) {
        ID3D11Texture2D_Release(sc->offscreen_tex);
        sc->offscreen_tex = NULL;
    }
}

static int dx_swapchain_bind_targets(DxSwapchainState *sc) {
    ID3D11Texture2D *backbuf = NULL;
    HRESULT hr;
    UINT fmt_support = 0;
    int can_uav = 0;

    dx_swapchain_release_targets(sc);
    hr = IDXGISwapChain_GetBuffer(sc->swapchain, 0, &IID_ID3D11Texture2D, (void **)&backbuf);
    if (FAILED(hr) || !backbuf) {
        dx_set_error("IDXGISwapChain::GetBuffer failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }

    if (SUCCEEDED(ID3D11Device_CheckFormatSupport(sc->device, DXGI_FORMAT_B8G8R8A8_UNORM, &fmt_support))) {
        if (fmt_support & D3D11_FORMAT_SUPPORT_TYPED_UNORDERED_ACCESS_VIEW) {
            can_uav = 1;
        }
    }

    if (sc->has_back_uav && can_uav) {
        D3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
        memset(&uav_desc, 0, sizeof(uav_desc));
        uav_desc.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
        uav_desc.ViewDimension = D3D11_UAV_DIMENSION_TEXTURE2D;
        uav_desc.Texture2D.MipSlice = 0;
        hr = ID3D11Device_CreateUnorderedAccessView(sc->device, (ID3D11Resource *)backbuf,
                                                    &uav_desc, &sc->back_uav);
        if (SUCCEEDED(hr) && sc->back_uav) {
            sc->use_vs_ps = 0;
            ID3D11Texture2D_Release(backbuf);
            return 1;
        }
        sc->has_back_uav = 0;
    }

    if (can_uav) {
        D3D11_TEXTURE2D_DESC tdesc;
        D3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
        memset(&tdesc, 0, sizeof(tdesc));
        tdesc.Width = sc->w;
        tdesc.Height = sc->h;
        tdesc.MipLevels = 1;
        tdesc.ArraySize = 1;
        tdesc.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
        tdesc.SampleDesc.Count = 1;
        tdesc.Usage = D3D11_USAGE_DEFAULT;
        tdesc.BindFlags = D3D11_BIND_UNORDERED_ACCESS;
        if (SUCCEEDED(ID3D11Device_CreateTexture2D(sc->device, &tdesc, NULL, &sc->offscreen_tex)) &&
            sc->offscreen_tex) {
            memset(&uav_desc, 0, sizeof(uav_desc));
            uav_desc.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
            uav_desc.ViewDimension = D3D11_UAV_DIMENSION_TEXTURE2D;
            if (SUCCEEDED(ID3D11Device_CreateUnorderedAccessView(sc->device,
                                                                (ID3D11Resource *)sc->offscreen_tex,
                                                                &uav_desc, &sc->offscreen_uav)) &&
                sc->offscreen_uav) {
                sc->use_vs_ps = 0;
                ID3D11Texture2D_Release(backbuf);
                return 1;
            }
        }
        dx_swapchain_release_targets(sc);
    }

    hr = ID3D11Device_CreateRenderTargetView(sc->device, (ID3D11Resource *)backbuf, NULL, &sc->rtv);
    ID3D11Texture2D_Release(backbuf);
    if (FAILED(hr) || !sc->rtv) {
        dx_set_error("CreateRenderTargetView(backbuffer) failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }
    sc->use_vs_ps = 1;
    return 1;
}

/* --------------------------------------------------------------------------
 * Public C-ABI Exports
 * -------------------------------------------------------------------------- */

int64_t spl_dx_init(void) {
    if (!dx_enter()) return 0;
    int ok = dx_ensure_runtime();
    dx_leave();
    return ok ? 1 : 0;
}

int64_t spl_dx_is_available(void) {
    int64_t count = 0;
    if (!dx_enter()) return 0;
    if (dx_ensure_runtime()) {
        IDXGIAdapter1 *a = dx_find_hardware_adapter(-1, &count);
        if (a) IDXGIAdapter1_Release(a);
    }
    dx_leave();
    return count > 0 ? 1 : 0;
}

int64_t spl_dx_adapter_count(void) {
    int64_t count = 0;
    if (!dx_enter()) return 0;
    if (dx_ensure_runtime()) {
        IDXGIAdapter1 *a = dx_find_hardware_adapter(-1, &count);
        if (a) IDXGIAdapter1_Release(a);
    }
    dx_leave();
    return count;
}

int64_t spl_dx_create_device(int64_t adapter_idx) {
    static const D3D_FEATURE_LEVEL levels[] = {
        D3D_FEATURE_LEVEL_11_1,
        D3D_FEATURE_LEVEL_11_0
    };
    IDXGIAdapter1 *adapter = NULL;
    DxDeviceState *dev = NULL;
    D3D_FEATURE_LEVEL selected = (D3D_FEATURE_LEVEL)0;
    D3D11_BUFFER_DESC cb_desc;
    HRESULT hr;
    int64_t handle = 0;

    if (adapter_idx < 0) return 0;
    if (!dx_enter()) return 0;
    if (!dx_ensure_runtime()) goto fail;

    adapter = dx_find_hardware_adapter(adapter_idx, NULL);
    if (!adapter) {
        dx_set_error("no non-WARP hardware DXGI adapter at index %lld", (long long)adapter_idx);
        goto fail;
    }

    dev = (DxDeviceState *)calloc(1, sizeof(DxDeviceState));
    if (!dev) goto fail;

    hr = g_D3D11CreateDevice((IDXGIAdapter *)adapter, D3D_DRIVER_TYPE_UNKNOWN, NULL,
                             D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                             levels, 2, D3D11_SDK_VERSION,
                             &dev->device, &selected, &dev->context);
    if (hr == E_INVALIDARG) {
        hr = g_D3D11CreateDevice((IDXGIAdapter *)adapter, D3D_DRIVER_TYPE_UNKNOWN, NULL,
                                 D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                                 &levels[1], 1, D3D11_SDK_VERSION,
                                 &dev->device, &selected, &dev->context);
    }
    IDXGIAdapter1_Release(adapter);
    adapter = NULL;

    if (FAILED(hr) || !dev->device || !dev->context || selected < D3D_FEATURE_LEVEL_11_0) {
        dx_set_error("D3D11CreateDevice failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    ID3D11DeviceContext_QueryInterface(dev->context, &IID_ID3D11DeviceContext1, (void **)&dev->context1);
    dev->feature_level = selected;
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    if (SUCCEEDED(ID3D11Device_QueryInterface(dev->device, &IID_ID3D11Device5, (void **)&dev->device5)) &&
        dev->device5 &&
        SUCCEEDED(ID3D11DeviceContext_QueryInterface(dev->context, &IID_ID3D11DeviceContext4, (void **)&dev->context4)) &&
        dev->context4) {
        if (SUCCEEDED(ID3D11Device5_CreateFence(dev->device5, 0, D3D11_FENCE_FLAG_NONE, &IID_ID3D11Fence, (void **)&dev->idle_fence))) {
            dev->idle_fence_event = CreateEventW(NULL, FALSE, FALSE, NULL);
        }
    }
#endif
    {
        IDXGIDevice *dxgi_dev_meta = NULL;
        IDXGIAdapter *adapter_meta = NULL;
        DXGI_ADAPTER_DESC adesc;
        if (SUCCEEDED(ID3D11Device_QueryInterface(dev->device, &IID_IDXGIDevice, (void **)&dxgi_dev_meta)) && dxgi_dev_meta) {
            if (SUCCEEDED(IDXGIDevice_GetAdapter(dxgi_dev_meta, &adapter_meta)) && adapter_meta) {
                memset(&adesc, 0, sizeof(adesc));
                if (SUCCEEDED(IDXGIAdapter_GetDesc(adapter_meta, &adesc))) {
                    int n = WideCharToMultiByte(CP_UTF8, 0, adesc.Description, -1, dev->adapter_name, sizeof(dev->adapter_name), NULL, NULL);
                    if (n <= 0) dev->adapter_name[0] = '\0';
                    dev->dedicated_vram_bytes = (uint64_t)adesc.DedicatedVideoMemory;
                    snprintf(dev->driver_identity, sizeof(dev->driver_identity),
                             "dxgi-vendor=0x%04x device=0x%04x rev=%u",
                             (unsigned)adesc.VendorId, (unsigned)adesc.DeviceId, (unsigned)adesc.Revision);
                }
                IDXGIAdapter_Release(adapter_meta);
            }
            IDXGIDevice_Release(dxgi_dev_meta);
        }
    }

    {
        D3D11_FEATURE_DATA_D3D11_OPTIONS opts;
        memset(&opts, 0, sizeof(opts));
        if (SUCCEEDED(ID3D11Device_CheckFeatureSupport(
                dev->device, D3D11_FEATURE_D3D11_OPTIONS, &opts, sizeof(opts))) &&
            opts.MapNoOverwriteOnDynamicBufferSRV) {
            dev->can_map_no_overwrite_srv = 1;
        }
    }

    dev->identity = dx_adapter_identity_from_device(dev->device);
    if (dev->identity <= 0) {
        dx_set_error("adapter rejected by WARP/identity check");
        goto fail;
    }

    memset(&cb_desc, 0, sizeof(cb_desc));
    cb_desc.ByteWidth = SPL_DX_CBUF_MAX_BYTES;
    cb_desc.Usage = D3D11_USAGE_DYNAMIC;
    cb_desc.BindFlags = D3D11_BIND_CONSTANT_BUFFER;
    cb_desc.CPUAccessFlags = D3D11_CPU_ACCESS_WRITE;
    hr = ID3D11Device_CreateBuffer(dev->device, &cb_desc, NULL, &dev->cb0);
    if (FAILED(hr) || !dev->cb0) {
        dx_set_error("CreateBuffer(cb0) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_DEVICE, dev);
    if (handle <= 0) goto fail;
    dev->handle = handle;
    dx_set_error("");
    dx_leave();
    return handle;

fail:
    if (adapter) IDXGIAdapter1_Release(adapter);
    if (dev) {
        dx_device_release_resources(dev);
        free(dev);
    }
    dx_leave();
    return 0;
}

int64_t spl_dx_device_identity(int64_t dev_h) {
    DxDeviceState *dev;
    int64_t id = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) id = dev->identity;
    dx_leave();
    return id;
}

int64_t spl_dx_destroy_device(int64_t dev_h) {
    DxDeviceState *dev;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_free_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev) {
        dx_leave();
        return 0;
    }
    dx_device_release_resources(dev);
    free(dev);
    dx_leave();
    return 1;
}

int64_t spl_dx_last_error_into(int64_t buf_ptr, int64_t cap) {
    size_t len;
    size_t copy_len;
    char *dst;
    if (buf_ptr == 0 || cap <= 0) return 0;
    if (!dx_enter()) return 0;
    dst = (char *)(uintptr_t)buf_ptr;
    len = strlen(g_last_error);
    copy_len = (len < (size_t)(cap - 1)) ? len : (size_t)(cap - 1);
    if (copy_len > 0) memcpy(dst, g_last_error, copy_len);
    dst[copy_len] = '\0';
    dx_leave();
    return (int64_t)copy_len;
}

int64_t spl_dx_alloc_rw_buffer(int64_t dev_h, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st = NULL;
    uint64_t req_bytes;
    uint64_t alloc_bytes;
    UINT num_elems;
    D3D11_BUFFER_DESC bdesc;
    D3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
    D3D11_SHADER_RESOURCE_VIEW_DESC srv_desc;
    HRESULT hr;
    int64_t handle = 0;

    if (byte_len <= 0 || (uint64_t)byte_len > (uint64_t)UINT32_MAX - 3u) return 0;
    req_bytes = (uint64_t)byte_len;
    alloc_bytes = (req_bytes + 3u) & ~(uint64_t)3u;
    num_elems = (UINT)(alloc_bytes / 4u);
    if (num_elems == 0) return 0;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) {
        dx_set_error("alloc_rw_buffer: invalid device");
        goto fail;
    }

    buf_st = (DxBufferState *)calloc(1, sizeof(DxBufferState));
    if (!buf_st) goto fail;
    buf_st->dev_handle = dev_h;
    buf_st->byte_len = req_bytes;
    buf_st->alloc_bytes = alloc_bytes;

    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.ByteWidth = (UINT)alloc_bytes;
    bdesc.Usage = D3D11_USAGE_DEFAULT;
    bdesc.BindFlags = D3D11_BIND_UNORDERED_ACCESS | D3D11_BIND_SHADER_RESOURCE;
    bdesc.CPUAccessFlags = 0;
    bdesc.MiscFlags = D3D11_RESOURCE_MISC_BUFFER_STRUCTURED;
    bdesc.StructureByteStride = 4;
    hr = ID3D11Device_CreateBuffer(dev->device, &bdesc, NULL, &buf_st->buf);
    if (FAILED(hr) || !buf_st->buf) {
        dx_set_error("CreateBuffer(rw, %llu) failed: 0x%08lx",
                     (unsigned long long)alloc_bytes, (unsigned long)hr);
        goto fail;
    }

    memset(&uav_desc, 0, sizeof(uav_desc));
    uav_desc.Format = DXGI_FORMAT_UNKNOWN;
    uav_desc.ViewDimension = D3D11_UAV_DIMENSION_BUFFER;
    uav_desc.Buffer.FirstElement = 0;
    uav_desc.Buffer.NumElements = num_elems;
    uav_desc.Buffer.Flags = 0;
    hr = ID3D11Device_CreateUnorderedAccessView(dev->device, (ID3D11Resource *)buf_st->buf,
                                                &uav_desc, &buf_st->uav);
    if (FAILED(hr) || !buf_st->uav) {
        dx_set_error("CreateUnorderedAccessView failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    memset(&srv_desc, 0, sizeof(srv_desc));
    srv_desc.Format = DXGI_FORMAT_UNKNOWN;
    srv_desc.ViewDimension = D3D11_SRV_DIMENSION_BUFFER;
    srv_desc.Buffer.FirstElement = 0;
    srv_desc.Buffer.NumElements = num_elems;
    hr = ID3D11Device_CreateShaderResourceView(dev->device, (ID3D11Resource *)buf_st->buf,
                                               &srv_desc, &buf_st->srv);
    if (FAILED(hr) || !buf_st->srv) {
        dx_set_error("CreateShaderResourceView failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_BUFFER, buf_st);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (buf_st) {
        if (buf_st->srv) ID3D11ShaderResourceView_Release(buf_st->srv);
        if (buf_st->uav) ID3D11UnorderedAccessView_Release(buf_st->uav);
        if (buf_st->buf) ID3D11Buffer_Release(buf_st->buf);
        free(buf_st);
    }
    dx_leave();
    return 0;
}

int64_t spl_dx_upload_buffer_offset(int64_t dev_h, int64_t buf_h, int64_t dst_byte_off,
                                    int64_t host_ptr, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st;
    ID3D11Buffer *upload_buf;
    D3D11_MAPPED_SUBRESOURCE mapped;
    D3D11_BOX src_box;
    D3D11_MAP map_type;
    uint64_t aligned_len;
    uint64_t write_off;
    HRESULT hr;

    if (byte_len == 0) return 1;
    if (dst_byte_off < 0 || byte_len < 0 || host_ptr == 0) return 0;
    if ((uint64_t)byte_len > UINT32_MAX - 15u || (uint64_t)dst_byte_off > UINT32_MAX) return 0;
    if (!dx_enter()) return 0;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    buf_st = (DxBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !buf_st || !buf_st->buf) {
        dx_set_error("upload_buffer: invalid device or buffer");
        dx_leave();
        return 0;
    }
    if ((uint64_t)dst_byte_off + (uint64_t)byte_len > buf_st->alloc_bytes) {
        dx_set_error("upload_buffer: range [%lld, +%lld) exceeds buffer size %llu",
                     (long long)dst_byte_off, (long long)byte_len,
                     (unsigned long long)buf_st->alloc_bytes);
        dx_leave();
        return 0;
    }

    aligned_len = ((uint64_t)byte_len + 15u) & ~(uint64_t)15u;
    upload_buf = dx_acquire_upload_buf(dev, aligned_len);
    if (!upload_buf) {
        dx_leave();
        return 0;
    }

    if (dev->can_map_no_overwrite_srv &&
        dev->upload_cursor > 0 &&
        dev->upload_cursor + aligned_len <= dev->upload_cap) {
        map_type = D3D11_MAP_WRITE_NO_OVERWRITE;
        write_off = dev->upload_cursor;
    } else {
        map_type = D3D11_MAP_WRITE_DISCARD;
        write_off = 0;
    }

    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(dev->context, (ID3D11Resource *)upload_buf,
                                 0, map_type, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) {
        dx_set_error("Map(upload_buf) failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }
    dev->upload_cursor = write_off + aligned_len;
    memcpy((uint8_t *)mapped.pData + write_off, (const void *)(uintptr_t)host_ptr, (size_t)byte_len);
    ID3D11DeviceContext_Unmap(dev->context, (ID3D11Resource *)upload_buf, 0);

    src_box.left = (UINT)write_off;
    src_box.top = 0;
    src_box.front = 0;
    src_box.right = (UINT)(write_off + (uint64_t)byte_len);
    src_box.bottom = 1;
    src_box.back = 1;
    ID3D11DeviceContext_CopySubresourceRegion(dev->context, (ID3D11Resource *)buf_st->buf,
                                             0, (UINT)dst_byte_off, 0, 0,
                                             (ID3D11Resource *)upload_buf, 0, &src_box);
    dx_leave();
    return 1;
}

int64_t spl_dx_upload_buffer(int64_t dev_h, int64_t buf_h, int64_t host_ptr, int64_t byte_len) {
    return spl_dx_upload_buffer_offset(dev_h, buf_h, 0, host_ptr, byte_len);
}

static int dx_download_buffer_region_locked(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                            int64_t src_byte_off, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st;
    ID3D11Buffer *staging;
    D3D11_BOX src_box;
    D3D11_MAPPED_SUBRESOURCE mapped;
    HRESULT hr;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    buf_st = (DxBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !buf_st || !buf_st->buf) {
        dx_set_error("download_buffer: invalid device or buffer");
        return 0;
    }
    if ((uint64_t)src_byte_off + (uint64_t)byte_len > buf_st->alloc_bytes) {
        dx_set_error("download_buffer: range [%lld, +%lld) exceeds buffer size %llu",
                     (long long)src_byte_off, (long long)byte_len,
                     (unsigned long long)buf_st->alloc_bytes);
        return 0;
    }

    staging = dx_acquire_staging_read_buf(dev, (uint64_t)byte_len);
    if (!staging) {
        return 0;
    }

    src_box.left = (UINT)src_byte_off;
    src_box.top = 0;
    src_box.front = 0;
    src_box.right = (UINT)((uint64_t)src_byte_off + (uint64_t)byte_len);
    src_box.bottom = 1;
    src_box.back = 1;
    ID3D11DeviceContext_CopySubresourceRegion(dev->context, (ID3D11Resource *)staging,
                                             0, 0, 0, 0,
                                             (ID3D11Resource *)buf_st->buf, 0, &src_box);

    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(dev->context, (ID3D11Resource *)staging,
                                 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) {
        dx_set_error("Map(staging read) failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }
    memcpy((void *)(uintptr_t)host_ptr, mapped.pData, (size_t)byte_len);
    ID3D11DeviceContext_Unmap(dev->context, (ID3D11Resource *)staging, 0);
    return 1;
}

int64_t spl_dx_download_buffer_region(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                      int64_t src_byte_off, int64_t byte_len) {
    int ok;

    if (byte_len == 0) return 1;
    if (src_byte_off < 0 || byte_len < 0 || host_ptr == 0) return 0;
    if ((uint64_t)byte_len > UINT32_MAX || (uint64_t)src_byte_off > UINT32_MAX) return 0;
    if (!dx_enter()) return 0;
    ok = dx_download_buffer_region_locked(dev_h, buf_h, host_ptr, src_byte_off, byte_len);
    dx_leave();
    return ok ? 1 : 0;
}

int64_t spl_dx_download_buffer(int64_t dev_h, int64_t buf_h, int64_t host_ptr, int64_t byte_len) {
    return spl_dx_download_buffer_region(dev_h, buf_h, host_ptr, 0, byte_len);
}

int64_t spl_dx_download_buffer_region_with_checksum(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                                   int64_t src_byte_off, int64_t byte_len) {
    int ok;
    const uint32_t *dst;
    size_t words;
    size_t i;
    uint64_t sum = 0;

    if (src_byte_off < 0 || byte_len < 0 || (byte_len % 4) != 0) return -1;
    if ((uint64_t)byte_len > UINT32_MAX || (uint64_t)src_byte_off > UINT32_MAX) return -1;
    if (byte_len == 0) return 0;
    if (host_ptr == 0) return -1;
    if (!dx_enter()) return -1;
    ok = dx_download_buffer_region_locked(dev_h, buf_h, host_ptr, src_byte_off, byte_len);
    dx_leave();
    if (!ok) return -1;

    dst = (const uint32_t *)(uintptr_t)host_ptr;
    words = (size_t)byte_len / 4u;
    for (i = 0; i < words; i++) {
        sum += (uint64_t)dst[i];
    }
    return (int64_t)(sum % UINT64_C(2147483647));
}

int64_t spl_dx_download_buffer_with_checksum(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                            int64_t byte_len) {
    return spl_dx_download_buffer_region_with_checksum(dev_h, buf_h, host_ptr, 0, byte_len);
}

int64_t spl_dx_copy_buffer(int64_t dev_h, int64_t dst_h, int64_t src_h, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *dst_st;
    DxBufferState *src_st;
    D3D11_BOX src_box;

    if (byte_len == 0) return 1;
    if (byte_len < 0 || (uint64_t)byte_len > UINT32_MAX) return 0;
    if (!dx_enter()) return 0;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    dst_st = (DxBufferState *)dx_handle_get_locked(dst_h, DX_HANDLE_BUFFER);
    src_st = (DxBufferState *)dx_handle_get_locked(src_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !dst_st || !src_st) {
        dx_set_error("copy_buffer: invalid device or buffer");
        dx_leave();
        return 0;
    }
    if ((uint64_t)byte_len > dst_st->alloc_bytes || (uint64_t)byte_len > src_st->alloc_bytes) {
        dx_set_error("copy_buffer: byte_len %lld exceeds buffer bounds", (long long)byte_len);
        dx_leave();
        return 0;
    }
    if ((uint64_t)byte_len == dst_st->alloc_bytes && (uint64_t)byte_len == src_st->alloc_bytes) {
        ID3D11DeviceContext_CopyResource(dev->context, (ID3D11Resource *)dst_st->buf,
                                         (ID3D11Resource *)src_st->buf);
    } else {
        src_box.left = 0;
        src_box.top = 0;
        src_box.front = 0;
        src_box.right = (UINT)byte_len;
        src_box.bottom = 1;
        src_box.back = 1;
        ID3D11DeviceContext_CopySubresourceRegion(dev->context, (ID3D11Resource *)dst_st->buf,
                                                 0, 0, 0, 0,
                                                 (ID3D11Resource *)src_st->buf, 0, &src_box);
    }
    dx_leave();
    return 1;
}

int64_t spl_dx_free_buffer(int64_t buf_h) {
    DxBufferState *buf_st;
    if (!dx_enter()) return 0;
    buf_st = (DxBufferState *)dx_handle_free_locked(buf_h, DX_HANDLE_BUFFER);
    if (!buf_st) {
        dx_leave();
        return 0;
    }
    if (buf_st->srv) ID3D11ShaderResourceView_Release(buf_st->srv);
    if (buf_st->uav) ID3D11UnorderedAccessView_Release(buf_st->uav);
    if (buf_st->buf) ID3D11Buffer_Release(buf_st->buf);
    free(buf_st);
    dx_leave();
    return 1;
}

int64_t spl_dx_compile_cs(int64_t dev_h, int64_t hlsl_ptr, int64_t hlsl_len,
                          int64_t entry_ptr, int64_t entry_len) {
    DxDeviceState *dev;
    uint8_t *bc = NULL;
    size_t bc_len = 0;
    ID3D11ComputeShader *cs = NULL;
    DxComputeShaderState *cs_st = NULL;
    HRESULT hr;
    int64_t handle = 0;

    if (hlsl_ptr == 0 || hlsl_len <= 0 || entry_ptr == 0 || entry_len <= 0) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) {
        dx_set_error("compile_cs: invalid device");
        dx_leave();
        return 0;
    }

    if (!dx_compile_hlsl_cached((const char *)(uintptr_t)hlsl_ptr, (size_t)hlsl_len,
                                (const char *)(uintptr_t)entry_ptr, (size_t)entry_len,
                                "cs_5_0", &bc, &bc_len)) {
        dx_leave();
        return 0;
    }

    hr = ID3D11Device_CreateComputeShader(dev->device, bc, bc_len, NULL, &cs);
    free(bc);
    if (FAILED(hr) || !cs) {
        dx_set_error("CreateComputeShader failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }

    cs_st = (DxComputeShaderState *)calloc(1, sizeof(DxComputeShaderState));
    if (!cs_st) {
        ID3D11ComputeShader_Release(cs);
        dx_leave();
        return 0;
    }
    cs_st->dev_handle = dev_h;
    cs_st->cs = cs;
    handle = dx_handle_alloc_locked(DX_HANDLE_CS, cs_st);
    if (handle <= 0) {
        ID3D11ComputeShader_Release(cs);
        free(cs_st);
        dx_leave();
        return 0;
    }
    dx_leave();
    return handle;
}

int64_t spl_dx_destroy_cs(int64_t cs_h) {
    DxComputeShaderState *cs_st;
    if (!dx_enter()) return 0;
    cs_st = (DxComputeShaderState *)dx_handle_free_locked(cs_h, DX_HANDLE_CS);
    if (!cs_st) {
        dx_leave();
        return 0;
    }
    if (cs_st->cs) ID3D11ComputeShader_Release(cs_st->cs);
    free(cs_st);
    dx_leave();
    return 1;
}

int64_t spl_dx_register_kernel_slot(int64_t dev_h, int64_t slot_id, int64_t cs_h) {
    DxDeviceState *dev;
    DxComputeShaderState *cs_st = NULL;
    if (slot_id < 0 || slot_id >= SPL_DX_MAX_KERNEL_SLOTS) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev) {
        dx_set_error("register_kernel_slot: invalid device");
        dx_leave();
        return 0;
    }
    if (cs_h != 0) {
        cs_st = (DxComputeShaderState *)dx_handle_get_locked(cs_h, DX_HANDLE_CS);
        if (!cs_st || !cs_st->cs) {
            dx_set_error("register_kernel_slot: invalid cs handle");
            dx_leave();
            return 0;
        }
    }
    if (dev->slots[slot_id]) {
        ID3D11ComputeShader_Release(dev->slots[slot_id]);
        dev->slots[slot_id] = NULL;
    }
    if (cs_st) {
        ID3D11ComputeShader_AddRef(cs_st->cs);
        dev->slots[slot_id] = cs_st->cs;
    }
    dx_leave();
    return 1;
}

static int dx_dispatch_raw_locked(DxDeviceState *dev, ID3D11ComputeShader *cs,
                                  int64_t uav0_h, int64_t srv0_h, int64_t srv1_h,
                                  const void *cbuf, size_t cbuf_len,
                                  uint32_t gx, uint32_t gy) {
    ID3D11UnorderedAccessView *uav = NULL;
    ID3D11ShaderResourceView *srvs[2] = { NULL, NULL };

    if (!dev || !dev->context || !cs) return 0;
    if (gx == 0 || gy == 0) return 1;

    if (uav0_h != 0) {
        DxBufferState *b = (DxBufferState *)dx_handle_get_locked(uav0_h, DX_HANDLE_BUFFER);
        if (!b || !b->uav) {
            dx_set_error("dispatch: invalid uav0 buffer handle");
            return 0;
        }
        uav = b->uav;
    }
    if (srv0_h != 0) {
        DxBufferState *b = (DxBufferState *)dx_handle_get_locked(srv0_h, DX_HANDLE_BUFFER);
        if (!b || !b->srv) {
            dx_set_error("dispatch: invalid srv0 buffer handle");
            return 0;
        }
        srvs[0] = b->srv;
    }
    if (srv1_h != 0) {
        DxBufferState *b = (DxBufferState *)dx_handle_get_locked(srv1_h, DX_HANDLE_BUFFER);
        if (!b || !b->srv) {
            dx_set_error("dispatch: invalid srv1 buffer handle");
            return 0;
        }
        srvs[1] = b->srv;
    }

    if (cbuf && cbuf_len > 0) {
        if (!dx_update_cb0(dev, cbuf, cbuf_len)) return 0;
    }

    ID3D11DeviceContext_CSSetShader(dev->context, cs, NULL, 0);
    ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, 1, &uav, NULL);
    ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, 2, srvs);
    ID3D11DeviceContext_Dispatch(dev->context, gx, gy, 1);
    dx_unbind_cs_uav_srv(dev->context);
    return 1;
}

int64_t spl_dx_dispatch_1uav_2srv(int64_t dev_h, int64_t cs_h, int64_t uav0_buf,
                                  int64_t srv0_buf, int64_t srv1_buf,
                                  int64_t cbuf_ptr, int64_t cbuf_len, int64_t pack_gxy) {
    DxDeviceState *dev;
    DxComputeShaderState *cs_st;
    uint32_t gx = (uint32_t)((uint64_t)pack_gxy & 0xFFFFFFFFULL);
    uint32_t gy = (uint32_t)(((uint64_t)pack_gxy >> 32) & 0xFFFFFFFFULL);
    int ok;

    if (cbuf_len < 0 || cbuf_len > SPL_DX_CBUF_MAX_BYTES) return 0;
    if (cbuf_len > 0 && cbuf_ptr == 0) return 0;
    if (!dx_enter()) return 0;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    cs_st = (DxComputeShaderState *)dx_handle_get_locked(cs_h, DX_HANDLE_CS);
    if (!dev || !cs_st || !cs_st->cs) {
        dx_set_error("dispatch_1uav_2srv: invalid device or cs");
        dx_leave();
        return 0;
    }

    ok = dx_dispatch_raw_locked(dev, cs_st->cs, uav0_buf, srv0_buf, srv1_buf,
                                (const void *)(uintptr_t)cbuf_ptr, (size_t)cbuf_len,
                                gx, gy);
    dx_leave();
    return ok ? 1 : 0;
}

int64_t spl_dx_dispatch_font_packed(int64_t dev_h, int64_t cs_h, int64_t atlas_srv_buf,
                                    int64_t dst_uav_buf, int64_t params_srv_buf,
                                    int64_t gx, int64_t gy) {
    DxDeviceState *dev;
    DxComputeShaderState *cs_st;
    uint32_t cb[4];
    int ok;

    if (gx < 0 || gy < 0 || gx > UINT32_MAX || gy > UINT32_MAX) return 0;
    if (!dx_enter()) return 0;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    cs_st = (DxComputeShaderState *)dx_handle_get_locked(cs_h, DX_HANDLE_CS);
    if (!dev || !cs_st || !cs_st->cs) {
        dx_set_error("dispatch_font_packed: invalid device or cs");
        dx_leave();
        return 0;
    }

    cb[0] = (uint32_t)gx;
    cb[1] = 0u;
    cb[2] = 0u;
    cb[3] = 0u;

    ok = dx_dispatch_raw_locked(dev, cs_st->cs, dst_uav_buf, atlas_srv_buf, params_srv_buf,
                                cb, sizeof(cb), (uint32_t)gx, (uint32_t)gy);
    dx_leave();
    return ok ? 1 : 0;
}

int64_t spl_dx_run_packed_frame(int64_t dev_h, int64_t fb_buf, int64_t cmds_ptr,
                                int64_t word_count, int64_t aux_scratch_buf) {
    DxDeviceState *dev;
    const uint32_t *cmds;
    int64_t pos = 0;
    int64_t ops = 0;
    ID3D11ComputeShader *last_cs = NULL;
    ID3D11UnorderedAccessView *last_uav = NULL;
    ID3D11ShaderResourceView *last_srv0 = NULL;
    ID3D11ShaderResourceView *last_srv1 = NULL;
    int64_t last_uav_h = 0;
    int64_t last_srv0_h = 0;
    int64_t last_srv1_h = 0;
    int cb0_bound = 0;
    uint8_t last_cb[256];
    size_t last_cb_len = 0;
    int last_cb_valid = 0;

    if (word_count < 0) return -1;
    if (word_count == 0) return 0;
    if (cmds_ptr == 0 || fb_buf <= 0) return -1;
    if (!dx_enter()) return -1;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->context) {
        dx_set_error("run_packed_frame: invalid device");
        dx_leave();
        return -1;
    }
    if (!dx_handle_get_locked(fb_buf, DX_HANDLE_BUFFER)) {
        dx_set_error("run_packed_frame: invalid fb_buf");
        dx_leave();
        return -1;
    }

    cmds = (const uint32_t *)(uintptr_t)cmds_ptr;
    while (pos < word_count) {
        uint32_t w0, cbuf_words, srv0_lo, srv0_hi, srv1_lo, srv1_hi, gx, gy;
        uint32_t slot_id;
        int64_t srv0_h, srv1_h, u0_h, t0_h;
        const void *cb_ptr = NULL;
        size_t cb_len = 0;
        ID3D11ComputeShader *cs;
        ID3D11UnorderedAccessView *uav = NULL;
        ID3D11ShaderResourceView *srvs[2] = { NULL, NULL };

        if (word_count - pos < SPL_DX_CMD_HEADER_WORDS) {
            dx_set_error("run_packed_frame: truncated command header at word %lld", (long long)pos);
            if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
            dx_leave();
            return -1;
        }
        w0         = cmds[pos + 0];
        cbuf_words = cmds[pos + 1];
        srv0_lo    = cmds[pos + 2];
        srv0_hi    = cmds[pos + 3];
        srv1_lo    = cmds[pos + 4];
        srv1_hi    = cmds[pos + 5];
        gx         = cmds[pos + 6];
        gy         = cmds[pos + 7];

        if (cbuf_words > (SPL_DX_CBUF_MAX_BYTES / 4u) ||
            (int64_t)cbuf_words > word_count - pos - SPL_DX_CMD_HEADER_WORDS) {
            dx_set_error("run_packed_frame: invalid cbuf_words %u at word %lld",
                         cbuf_words, (long long)pos);
            if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
            dx_leave();
            return -1;
        }

        slot_id = w0 & SPL_DX_CMD_SLOT_MASK;
        cs = dev->slots[slot_id];
        if (!cs) {
            dx_set_error("run_packed_frame: unregistered kernel slot %u", slot_id);
            if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
            dx_leave();
            return -1;
        }

        if (gx == 0 || gy == 0) {
            pos += SPL_DX_CMD_HEADER_WORDS + (int64_t)cbuf_words;
            ops++;
            continue;
        }

        srv0_h = (int64_t)(((uint64_t)srv0_hi << 32) | (uint64_t)srv0_lo);
        srv1_h = (int64_t)(((uint64_t)srv1_hi << 32) | (uint64_t)srv1_lo);

        if (w0 & SPL_DX_CMD_FLAG_AUX_UAV) {
            u0_h = aux_scratch_buf;
            t0_h = (srv0_h != 0) ? srv0_h : fb_buf;
        } else if (w0 & SPL_DX_CMD_FLAG_FB_UAV_AUX_SRV) {
            u0_h = fb_buf;
            t0_h = (srv0_h != 0) ? srv0_h : aux_scratch_buf;
        } else {
            u0_h = fb_buf;
            t0_h = srv0_h;
        }

        if (u0_h != 0) {
            DxBufferState *b = (DxBufferState *)dx_handle_get_locked(u0_h, DX_HANDLE_BUFFER);
            if (!b || !b->uav) {
                dx_set_error("dispatch: invalid uav0 buffer handle");
                if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
                dx_leave();
                return -1;
            }
            uav = b->uav;
        }
        if (t0_h != 0) {
            DxBufferState *b = (DxBufferState *)dx_handle_get_locked(t0_h, DX_HANDLE_BUFFER);
            if (!b || !b->srv) {
                dx_set_error("dispatch: invalid srv0 buffer handle");
                if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
                dx_leave();
                return -1;
            }
            srvs[0] = b->srv;
        }
        if (srv1_h != 0) {
            DxBufferState *b = (DxBufferState *)dx_handle_get_locked(srv1_h, DX_HANDLE_BUFFER);
            if (!b || !b->srv) {
                dx_set_error("dispatch: invalid srv1 buffer handle");
                if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
                dx_leave();
                return -1;
            }
            srvs[1] = b->srv;
        }

        if (cbuf_words > 0) {
            cb_ptr = (const void *)(cmds + pos + SPL_DX_CMD_HEADER_WORDS);
            cb_len = (size_t)cbuf_words * sizeof(uint32_t);
            if (!last_cb_valid || cb_len != last_cb_len || memcmp(last_cb, cb_ptr, cb_len) != 0) {
                if (!dx_update_cb0_data(dev, cb_ptr, cb_len)) {
                    if (last_uav || last_srv0 || last_srv1) dx_unbind_cs_uav_srv(dev->context);
                    dx_leave();
                    return -1;
                }
                if (cb_len <= sizeof(last_cb)) {
                    memcpy(last_cb, cb_ptr, cb_len);
                    last_cb_len = cb_len;
                    last_cb_valid = 1;
                } else {
                    last_cb_valid = 0;
                }
            }
            if (!cb0_bound) {
                ID3D11DeviceContext_CSSetConstantBuffers(dev->context, 0, 1, &dev->cb0);
                cb0_bound = 1;
            }
        }

        /* D3D11 SRV/UAV aliasing hazard: unbind conflicting SRV slot(s) before
         * promoting a previously-SRV resource to UAV, and ensure a previously-UAV
         * resource is unbound from UAV0 before binding it as SRV. */
        if (u0_h != 0 && (u0_h == last_srv0_h || u0_h == last_srv1_h)) {
            if (u0_h == last_srv0_h && u0_h == last_srv1_h) {
                ID3D11ShaderResourceView *null_srvs[2] = { NULL, NULL };
                ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, 2, null_srvs);
                last_srv0 = NULL;
                last_srv1 = NULL;
                last_srv0_h = 0;
                last_srv1_h = 0;
            } else if (u0_h == last_srv0_h) {
                ID3D11ShaderResourceView *null_srv = NULL;
                ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, 1, &null_srv);
                last_srv0 = NULL;
                last_srv0_h = 0;
            } else {
                ID3D11ShaderResourceView *null_srv = NULL;
                ID3D11DeviceContext_CSSetShaderResources(dev->context, 1, 1, &null_srv);
                last_srv1 = NULL;
                last_srv1_h = 0;
            }
        }
        if (last_uav_h != 0 && (t0_h == last_uav_h || srv1_h == last_uav_h) && uav == last_uav) {
            ID3D11UnorderedAccessView *null_uav[1] = { NULL };
            ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, 1, null_uav, NULL);
            last_uav = NULL;
            last_uav_h = 0;
        }

        if (cs != last_cs) {
            ID3D11DeviceContext_CSSetShader(dev->context, cs, NULL, 0);
            last_cs = cs;
        }
        if (uav != last_uav) {
            ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, 1, &uav, NULL);
            last_uav = uav;
            last_uav_h = u0_h;
        }
        if (srvs[0] != last_srv0 || srvs[1] != last_srv1) {
            ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, 2, srvs);
            last_srv0 = srvs[0];
            last_srv1 = srvs[1];
            last_srv0_h = t0_h;
            last_srv1_h = srv1_h;
        }

        ID3D11DeviceContext_Dispatch(dev->context, gx, gy, 1);

        pos += SPL_DX_CMD_HEADER_WORDS + (int64_t)cbuf_words;
        ops++;
    }

    if (last_uav || last_srv0 || last_srv1) {
        dx_unbind_cs_uav_srv(dev->context);
    }
    dx_leave();
    return ops;
}

/* --------------------------------------------------------------------------
 * Submission Fence Lifecycle
 * -------------------------------------------------------------------------- */

int64_t spl_dx_begin_batch(int64_t dev_h) {
    DxDeviceState *dev;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev) {
        dx_leave();
        return 0;
    }
    dev->in_batch = 1;
    dx_leave();
    return dev_h;
}

int64_t spl_dx_submit_batch(int64_t dev_h) {
    DxDeviceState *dev;
    DxSubmission *sub = NULL;
    D3D11_QUERY_DESC qdesc;
    HRESULT hr;
    int64_t id;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("submit_batch: invalid device");
        dx_leave();
        return 0;
    }
    dev->in_batch = 0;

    sub = (DxSubmission *)calloc(1, sizeof(DxSubmission));
    if (!sub) {
        dx_leave();
        return 0;
    }

    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = D3D11_QUERY_EVENT;
    hr = ID3D11Device_CreateQuery(dev->device, &qdesc, &sub->event_query);
    if (FAILED(hr) || !sub->event_query) {
        dx_set_error("CreateQuery(EVENT) failed: 0x%08lx", (unsigned long)hr);
        free(sub);
        dx_leave();
        return 0;
    }

    ID3D11Device_AddRef(dev->device);
    ID3D11DeviceContext_AddRef(dev->context);
    sub->device = dev->device;
    sub->context = dev->context;

    ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)sub->event_query);
    ID3D11DeviceContext_Flush(dev->context);

    if (g_next_sub_id <= 0 || g_next_sub_id == INT64_MAX) g_next_sub_id = 1;
    id = g_next_sub_id++;
    sub->id = id;
    sub->phase = SPL_DX_SUBMISSION_SUBMITTED;
    sub->next = g_submissions;
    g_submissions = sub;
    dx_leave();
    return id;
}

int64_t spl_dx_poll_submission(int64_t sub_id) {
    DxSubmission *sub;
    int phase;
    if (sub_id <= 0 || !dx_enter()) return -1;
    sub = dx_sub_find_locked(sub_id);
    if (!sub && dx_sub_was_retired_locked(sub_id)) {
        dx_leave();
        return SPL_DX_SUBMISSION_RETIRED;
    }
    phase = dx_sub_poll_locked(sub);
    dx_leave();
    return phase;
}

int64_t spl_dx_wait_submission(int64_t sub_id) {
    if (sub_id <= 0) return -1;
    for (;;) {
        DxSubmission *sub;
        HRESULT hr;
        if (!dx_enter()) return -1;
        sub = dx_sub_find_locked(sub_id);
        if (!sub) {
            int retired = dx_sub_was_retired_locked(sub_id);
            dx_leave();
            return retired ? SPL_DX_SUBMISSION_RETIRED : -1;
        }
        if (sub->phase != SPL_DX_SUBMISSION_SUBMITTED) {
            if (sub->phase == SPL_DX_SUBMISSION_GPU_FINISHED) {
                sub->phase = SPL_DX_SUBMISSION_COMPLETED;
            }
            int phase = sub->phase;
            dx_leave();
            return phase;
        }
        hr = ID3D11DeviceContext_GetData(sub->context, (ID3D11Asynchronous *)sub->event_query,
                                         NULL, 0, 0);
        if (hr == S_OK) {
            sub->phase = SPL_DX_SUBMISSION_COMPLETED;
            dx_leave();
            return SPL_DX_SUBMISSION_COMPLETED;
        }
        if (FAILED(hr)) {
            dx_set_error("wait_submission GetData failed: 0x%08lx", (unsigned long)hr);
            dx_leave();
            return -1;
        }
        dx_leave();
        Sleep(0);
    }
}

int64_t spl_dx_retire_submission(int64_t sub_id) {
    DxSubmission *sub;
    if (sub_id <= 0 || !dx_enter()) return -1;
    sub = dx_sub_find_locked(sub_id);
    if (!sub) {
        int retired = dx_sub_was_retired_locked(sub_id);
        dx_leave();
        return retired ? SPL_DX_SUBMISSION_RETIRED : -1;
    }
    dx_sub_note_retired_locked(sub->id);
    dx_sub_free_locked(sub);
    dx_leave();
    return SPL_DX_SUBMISSION_RETIRED;
}

/* --------------------------------------------------------------------------
 * Standalone D3D11 Fences & GPU Timestamp Queries
 * -------------------------------------------------------------------------- */

static uint64_t dx_qpc_now_ms(void) {
    LARGE_INTEGER freq, ctr;
    if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0) {
        return (uint64_t)GetTickCount64();
    }
    QueryPerformanceCounter(&ctr);
    return (uint64_t)((ctr.QuadPart * 1000LL) / freq.QuadPart);
}

static int dx_poll_query_wait_ms(ID3D11DeviceContext *ctx, ID3D11Query *query,
                                 void *out_data, UINT data_size, uint64_t timeout_ms) {
    uint64_t start_ms = dx_qpc_now_ms();
    for (;;) {
        HRESULT hr = ID3D11DeviceContext_GetData(
            ctx, (ID3D11Asynchronous *)query, out_data, data_size,
            D3D11_ASYNC_GETDATA_DONOTFLUSH);
        if (hr == S_OK) return 1;
        if (FAILED(hr)) return -1;
        if (timeout_ms == 0 || (dx_qpc_now_ms() - start_ms) >= timeout_ms) return 0;
        Sleep(0);
    }
}

int64_t spl_dx_scale_timestamp_ns(int64_t t0_arg, int64_t t1_arg, int64_t freq_arg, int64_t disjoint) {
    uint64_t t0 = (uint64_t)t0_arg;
    uint64_t t1 = (uint64_t)t1_arg;
    uint64_t freq = (uint64_t)freq_arg;
    uint64_t delta, sec, rem, rem_ns, ns;

    if (disjoint != 0 || freq_arg <= 0 || t1 < t0) return 0;
    delta = t1 - t0;
    sec = delta / freq;
    rem = delta % freq;
    if (sec > (uint64_t)INT64_MAX / UINT64_C(1000000000)) return INT64_MAX;
    rem_ns = (uint64_t)(((double)rem * 1000000000.0) / (double)freq);
    ns = sec * UINT64_C(1000000000) + rem_ns;
    if (ns > (uint64_t)INT64_MAX) return INT64_MAX;
    return (int64_t)ns;
}

int64_t spl_dx_fence_supported(int64_t dev_h) {
    DxDeviceState *dev;
    D3D11_QUERY_DESC qdesc;
    ID3D11Query *q = NULL;
    HRESULT hr;
    int ready;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("fence_supported: invalid device");
        dx_leave();
        return 0;
    }
    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = D3D11_QUERY_EVENT;
    hr = ID3D11Device_CreateQuery(dev->device, &qdesc, &q);
    if (FAILED(hr) || !q) {
        dx_set_error("CreateQuery(D3D11_QUERY_EVENT) failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }
    ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)q);
    ID3D11DeviceContext_Flush(dev->context);
    ready = dx_poll_query_wait_ms(dev->context, q, NULL, 0, 2000u);
    ID3D11Query_Release(q);
    dx_leave();
    return (ready == 1) ? 1 : 0;
}

int64_t spl_dx_create_fence(int64_t dev_h) {
    DxDeviceState *dev;
    DxFenceState *fence = NULL;
    D3D11_QUERY_DESC qdesc;
    HRESULT hr;
    int64_t handle;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("create_fence: invalid device");
        dx_leave();
        return 0;
    }

    fence = (DxFenceState *)calloc(1, sizeof(DxFenceState));
    if (!fence) {
        dx_leave();
        return 0;
    }

#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    if (dev->device5 && dev->context4) {
        ID3D11Fence *d3d_fence = NULL;
        HANDLE ev = NULL;
        if (SUCCEEDED(ID3D11Device5_CreateFence(dev->device5, 0, D3D11_FENCE_FLAG_NONE,
                                                &IID_ID3D11Fence, (void **)&d3d_fence)) && d3d_fence) {
            ev = CreateEventW(NULL, FALSE, FALSE, NULL);
            if (ev && SUCCEEDED(ID3D11DeviceContext4_Signal(dev->context4, d3d_fence, 1u))) {
                ID3D11DeviceContext_Flush(dev->context);
                ID3D11Device_AddRef(dev->device);
                ID3D11DeviceContext_AddRef(dev->context);
                fence->dev_handle = dev_h;
                fence->device = dev->device;
                fence->context = dev->context;
                fence->d3d_fence = d3d_fence;
                fence->fence_event = ev;
                fence->fence_value = 1u;
                fence->signaled = 0;
                handle = dx_handle_alloc_locked(DX_HANDLE_FENCE, fence);
                if (handle > 0) {
                    dx_leave();
                    return handle;
                }
                ID3D11DeviceContext_Release(fence->context);
                ID3D11Device_Release(fence->device);
            }
            if (ev) CloseHandle(ev);
            ID3D11Fence_Release(d3d_fence);
        }
    }
#endif

    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = D3D11_QUERY_EVENT;
    hr = ID3D11Device_CreateQuery(dev->device, &qdesc, &fence->event_query);
    if (FAILED(hr) || !fence->event_query) {
        dx_set_error("create_fence CreateQuery(EVENT) failed: 0x%08lx", (unsigned long)hr);
        free(fence);
        dx_leave();
        return 0;
    }

    ID3D11Device_AddRef(dev->device);
    ID3D11DeviceContext_AddRef(dev->context);
    fence->dev_handle = dev_h;
    fence->device = dev->device;
    fence->context = dev->context;
    fence->signaled = 0;

    ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)fence->event_query);
    ID3D11DeviceContext_Flush(dev->context);

    handle = dx_handle_alloc_locked(DX_HANDLE_FENCE, fence);
    if (handle <= 0) {
        ID3D11Query_Release(fence->event_query);
        ID3D11DeviceContext_Release(fence->context);
        ID3D11Device_Release(fence->device);
        free(fence);
        dx_leave();
        return 0;
    }
    dx_leave();
    return handle;
}

int64_t spl_dx_wait_fence(int64_t fence_h, int64_t timeout_ms) {
    uint64_t start_ms;
    if (fence_h <= 0) return -1;
    start_ms = dx_qpc_now_ms();
    for (;;) {
        DxFenceState *fence;
        HRESULT hr;
        if (!dx_enter()) return -1;
        fence = (DxFenceState *)dx_handle_get_locked(fence_h, DX_HANDLE_FENCE);
        if (!fence || !fence->context || (!fence->event_query
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
            && !fence->d3d_fence
#endif
        )) {
            dx_set_error("wait_fence: invalid fence handle");
            dx_leave();
            return -1;
        }
        if (fence->signaled) {
            dx_leave();
            return 1;
        }
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
        if (fence->d3d_fence) {
            UINT64 completed = ID3D11Fence_GetCompletedValue(fence->d3d_fence);
            if (completed >= fence->fence_value) {
                fence->signaled = 1;
                dx_leave();
                return 1;
            }
            if (timeout_ms == 0) {
                dx_leave();
                return 0;
            }
            if (fence->d3d_fence) {
                ID3D11Fence *fref = fence->d3d_fence;
                HANDLE ev = CreateEventW(NULL, FALSE, FALSE, NULL);
                uint64_t target = fence->fence_value;
                DWORD wait_ms = (timeout_ms < 0)
                    ? INFINITE
                    : ((timeout_ms >= (int64_t)INFINITE) ? (INFINITE - 1u) : (DWORD)timeout_ms);
                if (ev) {
                    ID3D11Fence_AddRef(fref);
                    hr = ID3D11Fence_SetEventOnCompletion(fref, target, ev);
                    dx_leave();
                    if (SUCCEEDED(hr)) {
                        DWORD wr = WaitForSingleObject(ev, wait_ms);
                        CloseHandle(ev);
                        ID3D11Fence_Release(fref);
                        if (wr == WAIT_OBJECT_0) {
                            if (dx_enter()) {
                                DxFenceState *f2 = (DxFenceState *)dx_handle_get_locked(fence_h, DX_HANDLE_FENCE);
                                if (f2) f2->signaled = 1;
                                dx_leave();
                            }
                            return 1;
                        }
                        return (wr == WAIT_TIMEOUT) ? 0 : -1;
                    }
                    CloseHandle(ev);
                    ID3D11Fence_Release(fref);
                    return -1;
                }
            }
        }
#endif
        hr = ID3D11DeviceContext_GetData(fence->context, (ID3D11Asynchronous *)fence->event_query,
                                         NULL, 0, D3D11_ASYNC_GETDATA_DONOTFLUSH);
        if (hr == S_OK) {
            fence->signaled = 1;
            dx_leave();
            return 1;
        }
        if (FAILED(hr)) {
            dx_set_error("wait_fence GetData failed: 0x%08lx", (unsigned long)hr);
            dx_leave();
            return -1;
        }
        if (timeout_ms == 0 || (timeout_ms > 0 && (dx_qpc_now_ms() - start_ms) >= (uint64_t)timeout_ms)) {
            dx_leave();
            return 0;
        }
        dx_leave();
        Sleep(0);
    }
}

int64_t spl_dx_destroy_fence(int64_t fence_h) {
    DxFenceState *fence;
    if (fence_h <= 0 || !dx_enter()) return 0;
    fence = (DxFenceState *)dx_handle_free_locked(fence_h, DX_HANDLE_FENCE);
    if (!fence) {
        dx_leave();
        return 0;
    }
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    if (fence->fence_event) CloseHandle(fence->fence_event);
    if (fence->d3d_fence) ID3D11Fence_Release(fence->d3d_fence);
#endif
    if (fence->event_query) ID3D11Query_Release(fence->event_query);
    if (fence->context) ID3D11DeviceContext_Release(fence->context);
    if (fence->device) ID3D11Device_Release(fence->device);
    free(fence);
    dx_leave();
    return 1;
}

int64_t spl_dx_timestamp_queries_supported(int64_t dev_h) {
    DxDeviceState *dev;
    D3D11_QUERY_DESC qd_disjoint, qd_ts;
    ID3D11Query *disjoint_q = NULL;
    ID3D11Query *t0_q = NULL;
    ID3D11Query *t1_q = NULL;
    D3D11_QUERY_DATA_TIMESTAMP_DISJOINT ddata;
    UINT64 t0 = 0, t1 = 0;
    HRESULT hr;
    int supported = 0;
    int attempt;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("timestamp_queries_supported: invalid device");
        dx_leave();
        return 0;
    }

    memset(&qd_disjoint, 0, sizeof(qd_disjoint));
    qd_disjoint.Query = D3D11_QUERY_TIMESTAMP_DISJOINT;
    hr = ID3D11Device_CreateQuery(dev->device, &qd_disjoint, &disjoint_q);
    if (FAILED(hr) || !disjoint_q) {
        dx_set_error("CreateQuery(TIMESTAMP_DISJOINT) unsupported: 0x%08lx", (unsigned long)hr);
        goto done;
    }

    memset(&qd_ts, 0, sizeof(qd_ts));
    qd_ts.Query = D3D11_QUERY_TIMESTAMP;
    hr = ID3D11Device_CreateQuery(dev->device, &qd_ts, &t0_q);
    if (FAILED(hr) || !t0_q) {
        dx_set_error("CreateQuery(TIMESTAMP t0) unsupported: 0x%08lx", (unsigned long)hr);
        goto done;
    }
    hr = ID3D11Device_CreateQuery(dev->device, &qd_ts, &t1_q);
    if (FAILED(hr) || !t1_q) {
        dx_set_error("CreateQuery(TIMESTAMP t1) unsupported: 0x%08lx", (unsigned long)hr);
        goto done;
    }

    for (attempt = 0; attempt < 2; attempt++) {
        memset(&ddata, 0, sizeof(ddata));
        t0 = 0;
        t1 = 0;
        ID3D11DeviceContext_Begin(dev->context, (ID3D11Asynchronous *)disjoint_q);
        ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)t0_q);
        ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)t1_q);
        ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)disjoint_q);
        ID3D11DeviceContext_Flush(dev->context);

        if (dx_poll_query_wait_ms(dev->context, disjoint_q, &ddata, sizeof(ddata), 2000u) != 1 ||
            dx_poll_query_wait_ms(dev->context, t0_q, &t0, sizeof(t0), 2000u) != 1 ||
            dx_poll_query_wait_ms(dev->context, t1_q, &t1, sizeof(t1), 2000u) != 1) {
            break;
        }
        if (ddata.Frequency > 0 && !ddata.Disjoint && t1 >= t0) {
            supported = 1;
            break;
        }
        if (ddata.Frequency > 0 && attempt == 0 && ddata.Disjoint) {
            continue;
        }
    }

done:
    if (t1_q) ID3D11Query_Release(t1_q);
    if (t0_q) ID3D11Query_Release(t0_q);
    if (disjoint_q) ID3D11Query_Release(disjoint_q);
    dx_leave();
    return supported ? 1 : 0;
}

int64_t spl_dx_create_timestamp_query(int64_t dev_h) {
    DxDeviceState *dev;
    DxTimestampQueryState *ts = NULL;
    D3D11_QUERY_DESC qd_disjoint, qd_ts;
    HRESULT hr;
    int64_t handle;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("create_timestamp_query: invalid device");
        dx_leave();
        return 0;
    }

    ts = (DxTimestampQueryState *)calloc(1, sizeof(DxTimestampQueryState));
    if (!ts) {
        dx_leave();
        return 0;
    }

    memset(&qd_disjoint, 0, sizeof(qd_disjoint));
    qd_disjoint.Query = D3D11_QUERY_TIMESTAMP_DISJOINT;
    hr = ID3D11Device_CreateQuery(dev->device, &qd_disjoint, &ts->disjoint_query);
    if (FAILED(hr) || !ts->disjoint_query) goto fail;

    memset(&qd_ts, 0, sizeof(qd_ts));
    qd_ts.Query = D3D11_QUERY_TIMESTAMP;
    hr = ID3D11Device_CreateQuery(dev->device, &qd_ts, &ts->t0_query);
    if (FAILED(hr) || !ts->t0_query) goto fail;
    hr = ID3D11Device_CreateQuery(dev->device, &qd_ts, &ts->t1_query);
    if (FAILED(hr) || !ts->t1_query) goto fail;

    ID3D11Device_AddRef(dev->device);
    ID3D11DeviceContext_AddRef(dev->context);
    ts->dev_handle = dev_h;
    ts->device = dev->device;
    ts->context = dev->context;
    ts->state = 0;

    handle = dx_handle_alloc_locked(DX_HANDLE_TS_QUERY, ts);
    if (handle <= 0) goto fail_refs;
    dx_leave();
    return handle;

fail_refs:
    ID3D11DeviceContext_Release(ts->context);
    ID3D11Device_Release(ts->device);
fail:
    if (ts->t1_query) ID3D11Query_Release(ts->t1_query);
    if (ts->t0_query) ID3D11Query_Release(ts->t0_query);
    if (ts->disjoint_query) ID3D11Query_Release(ts->disjoint_query);
    free(ts);
    dx_leave();
    return 0;
}

int64_t spl_dx_begin_timestamp_query(int64_t ts_h) {
    DxTimestampQueryState *ts;
    if (ts_h <= 0 || !dx_enter()) return 0;
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t0_query) {
        dx_set_error("begin_timestamp_query: invalid handle");
        dx_leave();
        return 0;
    }
    ID3D11DeviceContext_Begin(ts->context, (ID3D11Asynchronous *)ts->disjoint_query);
    ID3D11DeviceContext_End(ts->context, (ID3D11Asynchronous *)ts->t0_query);
    ts->state = 1;
    dx_leave();
    return 1;
}

int64_t spl_dx_end_timestamp_query(int64_t ts_h) {
    DxTimestampQueryState *ts;
    if (ts_h <= 0 || !dx_enter()) return 0;
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t1_query || ts->state != 1) {
        dx_set_error("end_timestamp_query: invalid handle or not begun");
        dx_leave();
        return 0;
    }
    ID3D11DeviceContext_End(ts->context, (ID3D11Asynchronous *)ts->t1_query);
    ID3D11DeviceContext_End(ts->context, (ID3D11Asynchronous *)ts->disjoint_query);
    ID3D11DeviceContext_Flush(ts->context);
    ts->state = 2;
    dx_leave();
    return 1;
}

int64_t spl_dx_resolve_timestamp_ns(int64_t ts_h, int64_t out_info_ptr) {
    DxTimestampQueryState *ts;
    D3D11_QUERY_DATA_TIMESTAMP_DISJOINT ddata;
    UINT64 t0 = 0, t1 = 0;
    int r_d, r_0, r_1;
    int64_t *out_info = (int64_t *)(uintptr_t)out_info_ptr;

    if (out_info) {
        out_info[0] = 0;
        out_info[1] = 0;
        out_info[2] = 0;
        out_info[3] = 0;
    }
    if (ts_h <= 0 || !dx_enter()) return -1;
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t0_query || !ts->t1_query || ts->state != 2) {
        dx_set_error("resolve_timestamp_ns: invalid handle or query not ended");
        dx_leave();
        return -1;
    }

    memset(&ddata, 0, sizeof(ddata));
    r_d = dx_poll_query_wait_ms(ts->context, ts->disjoint_query, &ddata, sizeof(ddata), 5000u);
    r_0 = (r_d == 1) ? dx_poll_query_wait_ms(ts->context, ts->t0_query, &t0, sizeof(t0), 5000u) : r_d;
    r_1 = (r_0 == 1) ? dx_poll_query_wait_ms(ts->context, ts->t1_query, &t1, sizeof(t1), 5000u) : r_0;
    dx_leave();

    if (r_d != 1 || r_0 != 1 || r_1 != 1) {
        return 0;
    }
    if (out_info) {
        out_info[0] = (int64_t)t0;
        out_info[1] = (int64_t)t1;
        out_info[2] = (int64_t)ddata.Frequency;
        out_info[3] = ddata.Disjoint ? 1 : 0;
    }
    return spl_dx_scale_timestamp_ns((int64_t)t0, (int64_t)t1,
                                     (int64_t)ddata.Frequency, ddata.Disjoint ? 1 : 0);
}

int64_t spl_dx_destroy_timestamp_query(int64_t ts_h) {
    DxTimestampQueryState *ts;
    if (ts_h <= 0 || !dx_enter()) return 0;
    ts = (DxTimestampQueryState *)dx_handle_free_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts) {
        dx_leave();
        return 0;
    }
    if (ts->t1_query) ID3D11Query_Release(ts->t1_query);
    if (ts->t0_query) ID3D11Query_Release(ts->t0_query);
    if (ts->disjoint_query) ID3D11Query_Release(ts->disjoint_query);
    if (ts->context) ID3D11DeviceContext_Release(ts->context);
    if (ts->device) ID3D11Device_Release(ts->device);
    free(ts);
    dx_leave();
    return 1;
}

/* --------------------------------------------------------------------------
 * DXGI HWND Swapchain
 * -------------------------------------------------------------------------- */

int64_t spl_dx_create_swapchain_hwnd(int64_t dev_h, int64_t hwnd_val, int64_t w, int64_t h) {
    DxDeviceState *dev;
    HWND hwnd = (HWND)(uintptr_t)hwnd_val;
    IDXGIDevice *dxgi_dev = NULL;
    IDXGIAdapter *adapter = NULL;
    IDXGIFactory2 *factory2 = NULL;
    IDXGISwapChain1 *sc1 = NULL;
    DxSwapchainState *sc = NULL;
    DXGI_SWAP_CHAIN_DESC1 sc_desc;
    HRESULT hr = E_FAIL;
    int has_back_uav = 0;
    int64_t handle = 0;

    if (!hwnd || w <= 0 || h <= 0 || w > 32768 || h > 32768) return 0;
    if (!dx_enter()) return 0;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("create_swapchain_hwnd: invalid device");
        goto fail;
    }

    hr = ID3D11Device_QueryInterface(dev->device, &IID_IDXGIDevice, (void **)&dxgi_dev);
    if (FAILED(hr) || !dxgi_dev) goto fail;
    hr = IDXGIDevice_GetAdapter(dxgi_dev, &adapter);
    if (FAILED(hr) || !adapter) goto fail;
    hr = IDXGIAdapter_GetParent(adapter, &IID_IDXGIFactory2, (void **)&factory2);
    if (FAILED(hr) || !factory2) {
        dx_set_error("GetParent(IDXGIFactory2) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    sc = (DxSwapchainState *)calloc(1, sizeof(DxSwapchainState));
    if (!sc) goto fail;

    memset(&sc_desc, 0, sizeof(sc_desc));
    sc_desc.Width = (UINT)w;
    sc_desc.Height = (UINT)h;
    sc_desc.Format = DXGI_FORMAT_B8G8R8A8_UNORM;
    sc_desc.Stereo = FALSE;
    sc_desc.SampleDesc.Count = 1;
    sc_desc.SampleDesc.Quality = 0;
    sc_desc.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT | DXGI_USAGE_UNORDERED_ACCESS;
    sc_desc.BufferCount = 2;
    sc_desc.Scaling = DXGI_SCALING_STRETCH;
    sc_desc.SwapEffect = DXGI_SWAP_EFFECT_FLIP_DISCARD;
    sc_desc.AlphaMode = DXGI_ALPHA_MODE_IGNORE;
#if defined(DXGI_SWAP_CHAIN_FLAG_FRAME_LATENCY_WAITABLE_OBJECT)
    sc_desc.Flags = DXGI_SWAP_CHAIN_FLAG_FRAME_LATENCY_WAITABLE_OBJECT;
#endif

    hr = IDXGIFactory2_CreateSwapChainForHwnd(factory2, (IUnknown *)dev->device, hwnd,
                                              &sc_desc, NULL, NULL, &sc1);
    if (SUCCEEDED(hr) && sc1) {
        has_back_uav = 1;
    } else {
        sc_desc.Flags = 0;
        hr = IDXGIFactory2_CreateSwapChainForHwnd(factory2, (IUnknown *)dev->device, hwnd,
                                                  &sc_desc, NULL, NULL, &sc1);
        if (SUCCEEDED(hr) && sc1) {
            has_back_uav = 1;
        } else {
            sc_desc.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT;
            hr = IDXGIFactory2_CreateSwapChainForHwnd(factory2, (IUnknown *)dev->device, hwnd,
                                                      &sc_desc, NULL, NULL, &sc1);
            if (FAILED(hr) || !sc1) {
                sc_desc.BufferCount = 1;
                sc_desc.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;
                hr = IDXGIFactory2_CreateSwapChainForHwnd(factory2, (IUnknown *)dev->device, hwnd,
                                                          &sc_desc, NULL, NULL, &sc1);
            }
        }
    }
    if (FAILED(hr) || !sc1) {
        dx_set_error("CreateSwapChainForHwnd failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    IDXGIFactory2_MakeWindowAssociation(factory2, hwnd, DXGI_MWA_NO_ALT_ENTER);

    sc->swapchain1 = sc1;
    IDXGISwapChain1_AddRef(sc->swapchain1);
#if defined(__IDXGISwapChain2_INTERFACE_DEFINED__)
    if (sc_desc.Flags != 0) {
        IDXGISwapChain2 *sc2 = NULL;
        if (SUCCEEDED(IDXGISwapChain1_QueryInterface(sc1, &IID_IDXGISwapChain2, (void **)&sc2)) && sc2) {
            IDXGISwapChain2_SetMaximumFrameLatency(sc2, 1);
            sc->frame_waitable = IDXGISwapChain2_GetFrameLatencyWaitableObject(sc2);
            IDXGISwapChain2_Release(sc2);
        }
    }
#endif
    hr = IDXGISwapChain1_QueryInterface(sc1, &IID_IDXGISwapChain, (void **)&sc->swapchain);
    IDXGISwapChain1_Release(sc1);
    sc1 = NULL;
    if (FAILED(hr) || !sc->swapchain) goto fail;

    ID3D11Device_AddRef(dev->device);
    ID3D11DeviceContext_AddRef(dev->context);
    sc->dev_handle = dev_h;
    sc->device = dev->device;
    sc->context = dev->context;
    sc->has_back_uav = has_back_uav;
    sc->swapchain_flags = sc_desc.Flags;
    sc->w = (uint32_t)w;
    sc->h = (uint32_t)h;
    sc->hwnd = hwnd;

    if (!dx_swapchain_bind_targets(sc)) goto fail;
    if (!dx_ensure_present_shaders_locked(dev, sc->use_vs_ps)) goto fail;

    handle = dx_handle_alloc_locked(DX_HANDLE_SWAPCHAIN, sc);
    if (handle <= 0) goto fail;

    IDXGIFactory2_Release(factory2);
    IDXGIAdapter_Release(adapter);
    IDXGIDevice_Release(dxgi_dev);
    dx_leave();
    return handle;

fail:
    if (sc) {
        dx_swapchain_release_targets(sc);
        if (sc->frame_waitable) CloseHandle(sc->frame_waitable);
        if (sc->swapchain1) IDXGISwapChain1_Release(sc->swapchain1);
        if (sc->swapchain) IDXGISwapChain_Release(sc->swapchain);
        if (sc->context) ID3D11DeviceContext_Release(sc->context);
        if (sc->device) ID3D11Device_Release(sc->device);
        free(sc);
    }
    if (sc1) IDXGISwapChain1_Release(sc1);
    if (factory2) IDXGIFactory2_Release(factory2);
    if (adapter) IDXGIAdapter_Release(adapter);
    if (dxgi_dev) IDXGIDevice_Release(dxgi_dev);
    dx_leave();
    return 0;
}

int64_t spl_dx_resize_swapchain(int64_t sc_h, int64_t w, int64_t h) {
    DxSwapchainState *sc;
    HRESULT hr;

    if (w <= 0 || h <= 0 || w > 32768 || h > 32768) return 0;
    if (!dx_enter()) return 0;

    sc = (DxSwapchainState *)dx_handle_get_locked(sc_h, DX_HANDLE_SWAPCHAIN);
    if (!sc || !sc->swapchain) {
        dx_set_error("resize_swapchain: invalid swapchain");
        dx_leave();
        return 0;
    }

    dx_swapchain_release_targets(sc);
    if (sc->context) ID3D11DeviceContext_Flush(sc->context);

    hr = IDXGISwapChain_ResizeBuffers(sc->swapchain, 0, (UINT)w, (UINT)h, DXGI_FORMAT_UNKNOWN, sc->swapchain_flags);
    if (FAILED(hr)) {
        dx_set_error("ResizeBuffers failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }

    sc->w = (uint32_t)w;
    sc->h = (uint32_t)h;
    if (!dx_swapchain_bind_targets(sc)) {
        dx_leave();
        return 0;
    }
    dx_leave();
    return 1;
}

int64_t spl_dx_present_buffer_dirty(int64_t sc_h, int64_t fb_buf_h, int64_t w, int64_t h,
                                    int64_t vsync, int64_t dirty_rects_ptr, int64_t dirty_count) {
    DxSwapchainState *sc;
    DxDeviceState *dev;
    DxBufferState *fb_st;
    uint32_t cb[4];
    HRESULT hr;

    if (w <= 0 || h <= 0) return 0;
    if (!dx_enter()) return 0;

    sc = (DxSwapchainState *)dx_handle_get_locked(sc_h, DX_HANDLE_SWAPCHAIN);
    fb_st = (DxBufferState *)dx_handle_get_locked(fb_buf_h, DX_HANDLE_BUFFER);
    if (!sc || !sc->swapchain || !fb_st || !fb_st->srv) {
        dx_set_error("present_buffer: invalid swapchain or framebuffer");
        dx_leave();
        return 0;
    }

    dev = (DxDeviceState *)dx_handle_get_locked(sc->dev_handle, DX_HANDLE_DEVICE);
    if (!dev || !dev->context) {
        dx_set_error("present_buffer: device destroyed");
        dx_leave();
        return 0;
    }

    if (sc->frame_waitable) {
        WaitForSingleObject(sc->frame_waitable, 100);
    }

    if ((uint32_t)w != sc->w || (uint32_t)h != sc->h) {
        dx_swapchain_release_targets(sc);
        hr = IDXGISwapChain_ResizeBuffers(sc->swapchain, 0, (UINT)w, (UINT)h, DXGI_FORMAT_UNKNOWN,
                                          sc->swapchain_flags);
        if (SUCCEEDED(hr)) {
            sc->w = (uint32_t)w;
            sc->h = (uint32_t)h;
        }
        if (!dx_swapchain_bind_targets(sc)) {
            dx_leave();
            return 0;
        }
    }

    if (!dx_ensure_present_shaders_locked(dev, sc->use_vs_ps)) {
        dx_leave();
        return 0;
    }

    cb[0] = (uint32_t)w;
    cb[1] = (uint32_t)h;
    cb[2] = sc->w;
    cb[3] = sc->h;
    if (!dx_update_cb0(dev, cb, sizeof(cb))) {
        dx_leave();
        return 0;
    }

    if (!sc->use_vs_ps && dev->present_cs && (sc->back_uav || sc->offscreen_uav)) {
        ID3D11UnorderedAccessView *target_uav = sc->back_uav ? sc->back_uav : sc->offscreen_uav;
        uint32_t copy_w = ((uint32_t)w < sc->w) ? (uint32_t)w : sc->w;
        uint32_t copy_h = ((uint32_t)h < sc->h) ? (uint32_t)h : sc->h;
        uint32_t gx = (copy_w + 7u) / 8u;
        uint32_t gy = (copy_h + 7u) / 8u;

        ID3D11DeviceContext_CSSetShader(dev->context, dev->present_cs, NULL, 0);
        ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, 1, &fb_st->srv);
        ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, 1, &target_uav, NULL);
        ID3D11DeviceContext_Dispatch(dev->context, gx, gy, 1);
        dx_unbind_cs_uav_srv(dev->context);

        if (!sc->back_uav && sc->offscreen_tex) {
            ID3D11Texture2D *backbuf = NULL;
            hr = IDXGISwapChain_GetBuffer(sc->swapchain, 0, &IID_ID3D11Texture2D, (void **)&backbuf);
            if (FAILED(hr) || !backbuf) {
                dx_set_error("present_buffer GetBuffer failed: 0x%08lx", (unsigned long)hr);
                dx_leave();
                return 0;
            }
            ID3D11DeviceContext_CopyResource(dev->context, (ID3D11Resource *)backbuf,
                                             (ID3D11Resource *)sc->offscreen_tex);
            ID3D11Texture2D_Release(backbuf);
        }
    } else if (sc->rtv && dev->present_vs && dev->present_ps) {
        D3D11_VIEWPORT vp;
        ID3D11RenderTargetView *null_rtv[1] = { NULL };
        ID3D11ShaderResourceView *null_srv[1] = { NULL };
        memset(&vp, 0, sizeof(vp));
        vp.Width = (FLOAT)sc->w;
        vp.Height = (FLOAT)sc->h;
        vp.MaxDepth = 1.0f;

        ID3D11DeviceContext_IASetInputLayout(dev->context, NULL);
        ID3D11DeviceContext_IASetPrimitiveTopology(dev->context, D3D11_PRIMITIVE_TOPOLOGY_TRIANGLELIST);
        ID3D11DeviceContext_RSSetViewports(dev->context, 1, &vp);
        ID3D11DeviceContext_OMSetRenderTargets(dev->context, 1, &sc->rtv, NULL);
        ID3D11DeviceContext_VSSetShader(dev->context, dev->present_vs, NULL, 0);
        ID3D11DeviceContext_PSSetShader(dev->context, dev->present_ps, NULL, 0);
        ID3D11DeviceContext_PSSetConstantBuffers(dev->context, 0, 1, &dev->cb0);
        ID3D11DeviceContext_PSSetShaderResources(dev->context, 0, 1, &fb_st->srv);
        ID3D11DeviceContext_Draw(dev->context, 3, 0);
        ID3D11DeviceContext_PSSetShaderResources(dev->context, 0, 1, null_srv);
        ID3D11DeviceContext_OMSetRenderTargets(dev->context, 1, null_rtv, NULL);
    } else {
        dx_set_error("present_buffer: no valid present target");
        dx_leave();
        return 0;
    }

    if (sc->swapchain1 && dirty_rects_ptr != 0 && dirty_count > 0 && dirty_count <= 256) {
        RECT rects[256];
        const int32_t *src_r = (const int32_t *)(uintptr_t)dirty_rects_ptr;
        UINT i;
        DXGI_PRESENT_PARAMETERS pp;
        for (i = 0; i < (UINT)dirty_count; i++) {
            LONG l = (LONG)src_r[i * 4 + 0];
            LONG t = (LONG)src_r[i * 4 + 1];
            LONG r = (LONG)src_r[i * 4 + 2];
            LONG b = (LONG)src_r[i * 4 + 3];
            if (l < 0) l = 0;
            if (t < 0) t = 0;
            if (r > (LONG)sc->w) r = (LONG)sc->w;
            if (b > (LONG)sc->h) b = (LONG)sc->h;
            rects[i].left = l;
            rects[i].top = t;
            rects[i].right = (r > l) ? r : l;
            rects[i].bottom = (b > t) ? b : t;
        }
        memset(&pp, 0, sizeof(pp));
        pp.DirtyRectsCount = (UINT)dirty_count;
        pp.pDirtyRects = rects;
        hr = IDXGISwapChain1_Present1(sc->swapchain1, vsync ? 1u : 0u, 0u, &pp);
        if (hr == DXGI_ERROR_INVALID_CALL) {
            hr = IDXGISwapChain_Present(sc->swapchain, vsync ? 1u : 0u, 0u);
        }
    } else {
        hr = IDXGISwapChain_Present(sc->swapchain, vsync ? 1u : 0u, 0u);
    }
    if (FAILED(hr)) {
        dx_set_error("IDXGISwapChain::Present failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }
    dx_leave();
    return 1;
}

int64_t spl_dx_present_buffer(int64_t sc_h, int64_t fb_buf_h, int64_t w, int64_t h, int64_t vsync) {
    return spl_dx_present_buffer_dirty(sc_h, fb_buf_h, w, h, vsync, 0, 0);
}

int64_t spl_dx_destroy_swapchain(int64_t sc_h) {
    DxSwapchainState *sc;
    if (!dx_enter()) return 0;
    sc = (DxSwapchainState *)dx_handle_free_locked(sc_h, DX_HANDLE_SWAPCHAIN);
    if (!sc) {
        dx_leave();
        return 0;
    }
    dx_swapchain_release_targets(sc);
    if (sc->frame_waitable) CloseHandle(sc->frame_waitable);
    if (sc->swapchain1) IDXGISwapChain1_Release(sc->swapchain1);
    if (sc->swapchain) IDXGISwapChain_Release(sc->swapchain);
    if (sc->context) ID3D11DeviceContext_Release(sc->context);
    if (sc->device) ID3D11Device_Release(sc->device);
    free(sc);
    dx_leave();
    return 1;
}

/* --------------------------------------------------------------------------
 * Metadata, Synchronization, Generic Compute & Region Readback Exports
 * -------------------------------------------------------------------------- */

static int64_t dx_copy_str_into(const char *src, int64_t buf_ptr, int64_t cap) {
    size_t len, copy_len;
    char *dst;
    if (!src || buf_ptr == 0 || cap <= 0) return 0;
    dst = (char *)(uintptr_t)buf_ptr;
    len = strlen(src);
    copy_len = (len < (size_t)(cap - 1)) ? len : (size_t)(cap - 1);
    if (copy_len > 0) memcpy(dst, src, copy_len);
    dst[copy_len] = '\0';
    return (int64_t)copy_len;
}

int64_t spl_dx_device_name_into(int64_t dev_h, int64_t buf_ptr, int64_t cap) {
    DxDeviceState *dev;
    int64_t n = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) n = dx_copy_str_into(dev->adapter_name, buf_ptr, cap);
    dx_leave();
    return n;
}

int64_t spl_dx_driver_identity_into(int64_t dev_h, int64_t buf_ptr, int64_t cap) {
    DxDeviceState *dev;
    int64_t n = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) n = dx_copy_str_into(dev->driver_identity, buf_ptr, cap);
    dx_leave();
    return n;
}

int64_t spl_dx_device_memory_bytes(int64_t dev_h) {
    DxDeviceState *dev;
    int64_t mem = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) mem = (int64_t)(dev->dedicated_vram_bytes > (uint64_t)INT64_MAX ? (uint64_t)INT64_MAX : dev->dedicated_vram_bytes);
    dx_leave();
    return mem;
}

int64_t spl_dx_device_feature_level(int64_t dev_h) {
    DxDeviceState *dev;
    int64_t fl = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) fl = (int64_t)dev->feature_level;
    dx_leave();
    return fl;
}

int64_t spl_dx_wait_idle(int64_t dev_h) {
    DxDeviceState *dev;
    int ok = 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_leave();
        return 0;
    }
#if defined(__ID3D11Device5_INTERFACE_DEFINED__) && defined(__ID3D11DeviceContext4_INTERFACE_DEFINED__)
    if (dev->idle_fence && dev->context4) {
        uint64_t next_val = ++dev->idle_fence_val;
        if (SUCCEEDED(ID3D11DeviceContext4_Signal(dev->context4, dev->idle_fence, next_val))) {
            HANDLE ev = NULL;
            ID3D11DeviceContext_Flush(dev->context);
            if (ID3D11Fence_GetCompletedValue(dev->idle_fence) >= next_val) {
                dx_leave();
                return 1;
            }
            ev = CreateEventW(NULL, FALSE, FALSE, NULL);
            if (ev) {
                ID3D11Fence *fref = dev->idle_fence;
                HRESULT hr_evt;
                ID3D11Fence_AddRef(fref);
                hr_evt = ID3D11Fence_SetEventOnCompletion(fref, next_val, ev);
                dx_leave();
                if (SUCCEEDED(hr_evt)) {
                    DWORD wr = WaitForSingleObject(ev, 10000);
                    CloseHandle(ev);
                    ID3D11Fence_Release(fref);
                    return (wr == WAIT_OBJECT_0) ? 1 : 0;
                }
                CloseHandle(ev);
                ID3D11Fence_Release(fref);
                return 0;
            }
        }
    }
#endif
    {
        D3D11_QUERY_DESC qd;
        ID3D11Query *q = NULL;
        memset(&qd, 0, sizeof(qd));
        qd.Query = D3D11_QUERY_EVENT;
        if (SUCCEEDED(ID3D11Device_CreateQuery(dev->device, &qd, &q)) && q) {
            ID3D11DeviceContext_End(dev->context, (ID3D11Asynchronous *)q);
            ID3D11DeviceContext_Flush(dev->context);
            ok = (dx_poll_query_wait_ms(dev->context, q, NULL, 0, 10000u) == 1);
            ID3D11Query_Release(q);
        }
    }
    dx_leave();
    return ok ? 1 : 0;
}

int64_t spl_dx_wait_fence_ns(int64_t fence_h, int64_t timeout_ns) {
    int64_t ms;
    if (timeout_ns < 0) ms = -1;
    else if (timeout_ns == 0) ms = 0;
    else ms = (timeout_ns + 999999LL) / 1000000LL;
    return spl_dx_wait_fence(fence_h, ms);
}

int64_t spl_dx_alloc_raw_buffer(int64_t dev_h, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st = NULL;
    uint64_t req_bytes, alloc_bytes;
    UINT num_elems;
    D3D11_BUFFER_DESC bdesc;
    D3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
    D3D11_SHADER_RESOURCE_VIEW_DESC srv_desc;
    HRESULT hr;
    int64_t handle = 0;

    if (byte_len <= 0 || (uint64_t)byte_len > (uint64_t)UINT32_MAX - 3u) return 0;
    req_bytes = (uint64_t)byte_len;
    alloc_bytes = (req_bytes + 3u) & ~(uint64_t)3u;
    num_elems = (UINT)(alloc_bytes / 4u);
    if (num_elems == 0) return 0;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }

    buf_st = (DxBufferState *)calloc(1, sizeof(DxBufferState));
    if (!buf_st) { dx_leave(); return 0; }
    buf_st->dev_handle = dev_h;
    buf_st->byte_len = req_bytes;
    buf_st->alloc_bytes = alloc_bytes;

    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.ByteWidth = (UINT)alloc_bytes;
    bdesc.Usage = D3D11_USAGE_DEFAULT;
    bdesc.BindFlags = D3D11_BIND_UNORDERED_ACCESS | D3D11_BIND_SHADER_RESOURCE;
    bdesc.MiscFlags = D3D11_RESOURCE_MISC_BUFFER_ALLOW_RAW_VIEWS;
    hr = ID3D11Device_CreateBuffer(dev->device, &bdesc, NULL, &buf_st->buf);
    if (FAILED(hr) || !buf_st->buf) goto fail;

    memset(&uav_desc, 0, sizeof(uav_desc));
    uav_desc.Format = DXGI_FORMAT_R32_TYPELESS;
    uav_desc.ViewDimension = D3D11_UAV_DIMENSION_BUFFER;
    uav_desc.Buffer.NumElements = num_elems;
    uav_desc.Buffer.Flags = D3D11_BUFFER_UAV_FLAG_RAW;
    hr = ID3D11Device_CreateUnorderedAccessView(dev->device, (ID3D11Resource *)buf_st->buf, &uav_desc, &buf_st->uav);
    if (FAILED(hr) || !buf_st->uav) goto fail;

    memset(&srv_desc, 0, sizeof(srv_desc));
    srv_desc.Format = DXGI_FORMAT_R32_TYPELESS;
    srv_desc.ViewDimension = D3D11_SRV_DIMENSION_BUFFEREX;
    srv_desc.BufferEx.NumElements = num_elems;
    srv_desc.BufferEx.Flags = D3D11_BUFFEREX_SRV_FLAG_RAW;
    hr = ID3D11Device_CreateShaderResourceView(dev->device, (ID3D11Resource *)buf_st->buf, &srv_desc, &buf_st->srv);
    if (FAILED(hr) || !buf_st->srv) goto fail;

    handle = dx_handle_alloc_locked(DX_HANDLE_BUFFER, buf_st);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (buf_st->srv) ID3D11ShaderResourceView_Release(buf_st->srv);
    if (buf_st->uav) ID3D11UnorderedAccessView_Release(buf_st->uav);
    if (buf_st->buf) ID3D11Buffer_Release(buf_st->buf);
    free(buf_st);
    dx_leave();
    return 0;
}

int64_t spl_dx_load_cs_dxbc(int64_t dev_h, int64_t dxbc_ptr, int64_t dxbc_len) {
    DxDeviceState *dev;
    ID3D11ComputeShader *cs = NULL;
    DxComputeShaderState *cs_st = NULL;
    HRESULT hr;
    int64_t handle;

    if (dxbc_ptr == 0 || dxbc_len < 32) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }

    hr = ID3D11Device_CreateComputeShader(dev->device, (const void *)(uintptr_t)dxbc_ptr,
                                          (SIZE_T)dxbc_len, NULL, &cs);
    if (FAILED(hr) || !cs) {
        dx_set_error("load_cs_dxbc CreateComputeShader failed: 0x%08lx", (unsigned long)hr);
        dx_leave();
        return 0;
    }
    cs_st = (DxComputeShaderState *)calloc(1, sizeof(DxComputeShaderState));
    if (!cs_st) { ID3D11ComputeShader_Release(cs); dx_leave(); return 0; }
    cs_st->dev_handle = dev_h;
    cs_st->cs = cs;
    handle = dx_handle_alloc_locked(DX_HANDLE_CS, cs_st);
    if (handle <= 0) { ID3D11ComputeShader_Release(cs); free(cs_st); dx_leave(); return 0; }
    dx_leave();
    return handle;
}

int64_t spl_dx_dispatch_compute(int64_t dev_h, int64_t cs_h,
                                int64_t uav_ptr, int64_t uav_count,
                                int64_t srv_ptr, int64_t srv_count,
                                int64_t cbuf_ptr, int64_t cbuf_bytes,
                                int64_t gx, int64_t gy, int64_t gz) {
    DxDeviceState *dev;
    DxComputeShaderState *cs_st;
    ID3D11UnorderedAccessView *uavs[8] = { NULL };
    ID3D11ShaderResourceView *srvs[16] = { NULL };
    ID3D11UnorderedAccessView *null_uavs[8] = { NULL };
    ID3D11ShaderResourceView *null_srvs[16] = { NULL };
    const int64_t *u_handles = (const int64_t *)(uintptr_t)uav_ptr;
    const int64_t *s_handles = (const int64_t *)(uintptr_t)srv_ptr;
    int64_t i;

    if (uav_count < 0 || uav_count > 8 || srv_count < 0 || srv_count > 16) return 0;
    if (cbuf_bytes < 0 || cbuf_bytes > SPL_DX_CBUF_MAX_BYTES) return 0;
    if (gx < 0 || gy < 0 || gz < 0 || gx > UINT32_MAX || gy > UINT32_MAX || gz > UINT32_MAX) return 0;
    if (gx == 0 || gy == 0 || gz == 0) return 1;
    if (uav_count > 0 && uav_ptr == 0) return 0;
    if (srv_count > 0 && srv_ptr == 0) return 0;
    if (cbuf_bytes > 0 && cbuf_ptr == 0) return 0;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    cs_st = (DxComputeShaderState *)dx_handle_get_locked(cs_h, DX_HANDLE_CS);
    if (!dev || !dev->context || !cs_st || !cs_st->cs) {
        dx_set_error("dispatch_compute: invalid device or cs");
        dx_leave();
        return 0;
    }

    for (i = 0; i < uav_count; i++) {
        if (u_handles[i] != 0) {
            DxBufferState *b = (DxBufferState *)dx_handle_get_locked(u_handles[i], DX_HANDLE_BUFFER);
            if (!b || !b->uav) { dx_set_error("dispatch_compute: invalid uav[%lld]", (long long)i); dx_leave(); return 0; }
            uavs[i] = b->uav;
        }
    }
    for (i = 0; i < srv_count; i++) {
        if (s_handles[i] != 0) {
            DxBufferState *b = (DxBufferState *)dx_handle_get_locked(s_handles[i], DX_HANDLE_BUFFER);
            if (!b || !b->srv) { dx_set_error("dispatch_compute: invalid srv[%lld]", (long long)i); dx_leave(); return 0; }
            srvs[i] = b->srv;
        }
    }

    if (cbuf_bytes > 0) {
        if (!dx_update_cb0(dev, (const void *)(uintptr_t)cbuf_ptr, (size_t)cbuf_bytes)) {
            dx_leave();
            return 0;
        }
    }

    ID3D11DeviceContext_CSSetShader(dev->context, cs_st->cs, NULL, 0);
    if (uav_count > 0) ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, (UINT)uav_count, uavs, NULL);
    if (srv_count > 0) ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, (UINT)srv_count, srvs);
    ID3D11DeviceContext_Dispatch(dev->context, (UINT)gx, (UINT)gy, (UINT)gz);
    if (uav_count > 0) ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, (UINT)uav_count, null_uavs, NULL);
    if (srv_count > 0) ID3D11DeviceContext_CSSetShaderResources(dev->context, 0, (UINT)srv_count, null_srvs);
    dx_leave();
    return 1;
}

int64_t spl_dx_dispatch_compute_desc(int64_t dev_h, int64_t cs_h, int64_t desc_ptr) {
    const int64_t *d = (const int64_t *)(uintptr_t)desc_ptr;
    if (!d) return 0;
    return spl_dx_dispatch_compute(dev_h, cs_h, d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7], d[8]);
}

int64_t spl_dx_uav_barrier(int64_t dev_h) {
    DxDeviceState *dev;
    ID3D11UnorderedAccessView *null_uavs[8] = { NULL };
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->context) { dx_leave(); return 0; }
    ID3D11DeviceContext_CSSetUnorderedAccessViews(dev->context, 0, 8, null_uavs, NULL);
    dx_leave();
    return 1;
}

int64_t spl_dx_reset_frame_ring(int64_t dev_h) {
    DxDeviceState *dev;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev) { dx_leave(); return 0; }
    dev->upload_cursor = 0;
    dx_leave();
    return 1;
}

int64_t spl_dx_download_region_u32(int64_t dev_h, int64_t buf_h, int64_t dst_ptr,
                                   int64_t buf_width_px, int64_t x, int64_t y,
                                   int64_t w, int64_t h) {
    DxDeviceState *dev;
    DxBufferState *buf_st;
    ID3D11Buffer *staging;
    D3D11_BOX src_box;
    D3D11_MAPPED_SUBRESOURCE mapped;
    uint64_t start_word, end_word, byte_off, byte_len;
    uint32_t *dst_u32;
    const uint32_t *src_u32;
    int64_t row;
    HRESULT hr;

    if (w == 0 || h == 0) return 1;
    if (dst_ptr == 0 || buf_width_px <= 0 || x < 0 || y < 0 || w < 0 || h < 0) return 0;
    if (x + w > buf_width_px) return 0;

    start_word = (uint64_t)y * (uint64_t)buf_width_px + (uint64_t)x;
    end_word = (uint64_t)(y + h - 1) * (uint64_t)buf_width_px + (uint64_t)(x + w);
    byte_off = start_word * sizeof(uint32_t);
    byte_len = (end_word - start_word) * sizeof(uint32_t);
    if (byte_len > UINT32_MAX || byte_off > UINT32_MAX) return 0;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    buf_st = (DxBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !buf_st || !buf_st->buf ||
        byte_off + byte_len > buf_st->alloc_bytes) {
        dx_leave();
        return 0;
    }

    staging = dx_acquire_staging_read_buf(dev, byte_len);
    if (!staging) { dx_leave(); return 0; }

    src_box.left = (UINT)byte_off;
    src_box.top = 0;
    src_box.front = 0;
    src_box.right = (UINT)(byte_off + byte_len);
    src_box.bottom = 1;
    src_box.back = 1;
    ID3D11DeviceContext_CopySubresourceRegion(dev->context, (ID3D11Resource *)staging, 0, 0, 0, 0,
                                             (ID3D11Resource *)buf_st->buf, 0, &src_box);

    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(dev->context, (ID3D11Resource *)staging, 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) { dx_leave(); return 0; }

    dst_u32 = (uint32_t *)(uintptr_t)dst_ptr;
    src_u32 = (const uint32_t *)mapped.pData;
    for (row = 0; row < h; row++) {
        memcpy(dst_u32 + (size_t)row * (size_t)w,
               src_u32 + (size_t)row * (size_t)buf_width_px,
               (size_t)w * sizeof(uint32_t));
    }
    ID3D11DeviceContext_Unmap(dev->context, (ID3D11Resource *)staging, 0);
    dx_leave();
    return 1;
}

#include "spl_directx_3d_impl.h"
