#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#define SPL_D3D12_BUILDING_DLL 1
#define COBJMACROS
#define CINTERFACE
#define WIN32_LEAN_AND_MEAN
#define INITGUID

#include "spl_d3d12.h"

#include <windows.h>
#include <initguid.h>
#include <d3d12.h>
#include <dxgi1_4.h>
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

#define DX12_INITIAL_HANDLE_CAP  256
#define DX12_RETIRED_ID_CACHE    256
#define DX12_DXBC_MAGIC          0x43425844u /* 'DXBC' (covers DXBC and DXIL containers) */

typedef enum D3d12HandleKind {
    DX12_HANDLE_NONE = 0,
    DX12_HANDLE_DEVICE = 1,
    DX12_HANDLE_BUFFER = 2,
    DX12_HANDLE_CS = 3,
    DX12_HANDLE_FENCE = 4,
    DX12_HANDLE_TS_QUERY = 5
} D3d12HandleKind;

typedef struct D3d12DeviceState {
    ID3D12Device *device;
    ID3D12CommandQueue *queue;
    ID3D12CommandAllocator *allocator;
    ID3D12GraphicsCommandList *cmd_list;
    ID3D12Fence *queue_fence;
    HANDLE queue_event;
    uint64_t next_fence_value;
    ID3D12Resource *uncertain_cbv;
    ID3D12Resource *uncertain_uav;
    ID3D12PipelineState *uncertain_pso;
    ID3D12RootSignature *uncertain_root_sig;
    int64_t compute_ticket;
    ID3D12InfoQueue *info_queue;
    int64_t identity;
    char adapter_name[256];
    int in_batch;
    int64_t handle;
} D3d12DeviceState;

typedef struct D3d12BufferState {
    int64_t dev_handle;
    ID3D12Resource *resource;
    D3D12_RESOURCE_STATES state;
    uint64_t byte_len;
} D3d12BufferState;

typedef struct D3d12ComputeShaderState {
    int64_t dev_handle;
    ID3D12RootSignature *root_sig;
    ID3D12PipelineState *pso;
} D3d12ComputeShaderState;

typedef struct D3d12HandleEntry {
    D3d12HandleKind kind;
    uint32_t gen;
    void *ptr;
} D3d12HandleEntry;

typedef struct D3d12Submission {
    int64_t id;
    int phase;
    ID3D12Fence *fence;
    uint64_t target_value;
    D3d12DeviceState *compute_owner;
    ID3D12Resource *cbv;
    ID3D12Resource *uav;
    ID3D12PipelineState *pso;
    ID3D12RootSignature *root_sig;
    struct D3d12Submission *next;
} D3d12Submission;

typedef struct D3d12FenceState {
    int64_t dev_handle;
    ID3D12Fence *fence;
    uint64_t target_value;
} D3d12FenceState;

typedef struct D3d12TimestampQueryState {
    int64_t dev_handle;
    ID3D12QueryHeap *query_heap;
    ID3D12Resource *readback_buf;
    int state; /* 0 = idle, 1 = begun, 2 = ended */
} D3d12TimestampQueryState;

/* --------------------------------------------------------------------------
 * Dynamically Loaded System DLL Entrypoints (kernel32-only link)
 * -------------------------------------------------------------------------- */

typedef HRESULT(WINAPI *PFN_CREATE_DXGI_FACTORY1)(REFIID riid, void **ppFactory);

static INIT_ONCE g_runtime_once = INIT_ONCE_STATIC_INIT;
static int g_runtime_ok = 0;
static PFN_D3D12_CREATE_DEVICE g_D3D12CreateDevice = NULL;
static PFN_D3D12_SERIALIZE_ROOT_SIGNATURE g_D3D12SerializeRootSignature = NULL;
static PFN_D3D12_GET_DEBUG_INTERFACE g_D3D12GetDebugInterface = NULL;
static PFN_CREATE_DXGI_FACTORY1 g_CreateDXGIFactory1 = NULL;
static int g_debug_layer_enabled = 0;

static INIT_ONCE g_compiler_once = INIT_ONCE_STATIC_INIT;
static int g_compiler_ok = 0;
static pD3DCompile g_D3DCompile = NULL;

/* --------------------------------------------------------------------------
 * Global State & Locking
 * -------------------------------------------------------------------------- */

static INIT_ONCE g_lock_once = INIT_ONCE_STATIC_INIT;
static CRITICAL_SECTION g_lock;

static D3d12HandleEntry *g_handles = NULL;
static uint32_t g_handle_cap = 0;
static uint32_t g_handle_next_gen = 1;

static D3d12Submission *g_submissions = NULL;
static int64_t g_next_sub_id = 1;
static int64_t g_retired_sub_ids[DX12_RETIRED_ID_CACHE];
static uint32_t g_retired_sub_cursor = 0;

static char g_last_error[512] = "";

static BOOL CALLBACK d3d12_init_lock_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    InitializeCriticalSection(&g_lock);
    return TRUE;
}

static int d3d12_lock_enter(void) {
    if (!InitOnceExecuteOnce(&g_lock_once, d3d12_init_lock_cb, NULL, NULL)) {
        return 0;
    }
    EnterCriticalSection(&g_lock);
    return 1;
}

static void d3d12_lock_leave(void) {
    LeaveCriticalSection(&g_lock);
}

static void d3d12_set_error(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(g_last_error, sizeof(g_last_error), fmt, ap);
    g_last_error[sizeof(g_last_error) - 1] = '\0';
    va_end(ap);
}

static void d3d12_clear_error(void) {
    g_last_error[0] = '\0';
}

/* --------------------------------------------------------------------------
 * Dynamic Loader (d3d12.dll, dxgi.dll, d3dcompiler_47.dll)
 * -------------------------------------------------------------------------- */

static BOOL CALLBACK d3d12_load_runtime_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    HMODULE d3d12_mod;
    HMODULE dxgi_mod;
    FARPROC p_create_dev;
    FARPROC p_ser_rs;
    FARPROC p_dbg;
    FARPROC p_dxgi;
    (void)once;
    (void)param;
    (void)ctx;

    d3d12_mod = LoadLibraryExW(L"d3d12.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!d3d12_mod) {
        d3d12_set_error("LoadLibraryExW(d3d12.dll) failed (gle=%lu)", (unsigned long)GetLastError());
        return FALSE;
    }
    dxgi_mod = LoadLibraryExW(L"dxgi.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dxgi_mod) {
        d3d12_set_error("LoadLibraryExW(dxgi.dll) failed (gle=%lu)", (unsigned long)GetLastError());
        return FALSE;
    }

    p_create_dev = GetProcAddress(d3d12_mod, "D3D12CreateDevice");
    p_ser_rs = GetProcAddress(d3d12_mod, "D3D12SerializeRootSignature");
    p_dbg = GetProcAddress(d3d12_mod, "D3D12GetDebugInterface");
    p_dxgi = GetProcAddress(dxgi_mod, "CreateDXGIFactory1");
    if (!p_create_dev || !p_ser_rs || !p_dxgi) {
        d3d12_set_error("GetProcAddress failed on d3d12.dll/dxgi.dll");
        return FALSE;
    }

    memcpy(&g_D3D12CreateDevice, &p_create_dev, sizeof(p_create_dev));
    memcpy(&g_D3D12SerializeRootSignature, &p_ser_rs, sizeof(p_ser_rs));
    if (p_dbg) {
        memcpy(&g_D3D12GetDebugInterface, &p_dbg, sizeof(p_dbg));
    }
    memcpy(&g_CreateDXGIFactory1, &p_dxgi, sizeof(p_dxgi));
    g_runtime_ok = 1;
    return TRUE;
}

static int d3d12_ensure_runtime(void) {
    InitOnceExecuteOnce(&g_runtime_once, d3d12_load_runtime_cb, NULL, NULL);
    return g_runtime_ok;
}

static BOOL CALLBACK d3d12_load_compiler_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    HMODULE mod;
    FARPROC p_compile;
    (void)once;
    (void)param;
    (void)ctx;

    mod = LoadLibraryExW(L"d3dcompiler_47.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!mod) {
        d3d12_set_error("LoadLibraryExW(d3dcompiler_47.dll) failed (gle=%lu)", (unsigned long)GetLastError());
        return FALSE;
    }
    p_compile = GetProcAddress(mod, "D3DCompile");
    if (!p_compile) {
        d3d12_set_error("GetProcAddress(D3DCompile) failed");
        return FALSE;
    }
    memcpy(&g_D3DCompile, &p_compile, sizeof(p_compile));
    g_compiler_ok = 1;
    return TRUE;
}

static int d3d12_ensure_compiler(void) {
    InitOnceExecuteOnce(&g_compiler_once, d3d12_load_compiler_cb, NULL, NULL);
    return g_compiler_ok;
}

/* --------------------------------------------------------------------------
 * Handle Table (64-bit packed: (gen << 32) | (index + 1))
 * -------------------------------------------------------------------------- */

static int64_t d3d12_handle_alloc_locked(D3d12HandleKind kind, void *ptr) {
    uint32_t i;
    uint32_t new_cap;
    D3d12HandleEntry *grown;
    uint32_t gen;

    if (!g_handles) {
        g_handles = (D3d12HandleEntry *)calloc(DX12_INITIAL_HANDLE_CAP, sizeof(D3d12HandleEntry));
        if (!g_handles) return 0;
        g_handle_cap = DX12_INITIAL_HANDLE_CAP;
    }
    for (i = 0; i < g_handle_cap; i++) {
        if (g_handles[i].kind == DX12_HANDLE_NONE) {
            gen = g_handle_next_gen++;
            if (g_handle_next_gen == 0 || g_handle_next_gen >= 0x7FFFFFFFu) {
                g_handle_next_gen = 1;
            }
            g_handles[i].kind = kind;
            g_handles[i].gen = gen;
            g_handles[i].ptr = ptr;
            return ((int64_t)gen << 32) | (int64_t)(i + 1u);
        }
    }
    if (g_handle_cap > UINT32_MAX / 2u) return 0;
    new_cap = g_handle_cap * 2u;
    grown = (D3d12HandleEntry *)realloc(g_handles, (size_t)new_cap * sizeof(D3d12HandleEntry));
    if (!grown) return 0;
    memset(grown + g_handle_cap, 0, (size_t)(new_cap - g_handle_cap) * sizeof(D3d12HandleEntry));
    i = g_handle_cap;
    g_handles = grown;
    g_handle_cap = new_cap;

    gen = g_handle_next_gen++;
    if (g_handle_next_gen == 0 || g_handle_next_gen >= 0x7FFFFFFFu) {
        g_handle_next_gen = 1;
    }
    g_handles[i].kind = kind;
    g_handles[i].gen = gen;
    g_handles[i].ptr = ptr;
    return ((int64_t)gen << 32) | (int64_t)(i + 1u);
}

static void *d3d12_handle_lookup_locked(int64_t handle, D3d12HandleKind expected) {
    uint64_t uh;
    uint32_t idx;
    uint32_t gen;
    if (handle <= 0 || !g_handles) return NULL;
    uh = (uint64_t)handle;
    idx = (uint32_t)(uh & 0xFFFFFFFFu);
    gen = (uint32_t)(uh >> 32);
    if (idx == 0 || idx > g_handle_cap || gen == 0) return NULL;
    idx -= 1u;
    if (g_handles[idx].kind != expected || g_handles[idx].gen != gen) return NULL;
    return g_handles[idx].ptr;
}

static void *d3d12_handle_free_locked(int64_t handle, D3d12HandleKind expected) {
    uint64_t uh;
    uint32_t idx;
    uint32_t gen;
    void *ptr;
    if (handle <= 0 || !g_handles) return NULL;
    uh = (uint64_t)handle;
    idx = (uint32_t)(uh & 0xFFFFFFFFu);
    gen = (uint32_t)(uh >> 32);
    if (idx == 0 || idx > g_handle_cap || gen == 0) return NULL;
    idx -= 1u;
    if (g_handles[idx].kind != expected || g_handles[idx].gen != gen) return NULL;
    ptr = g_handles[idx].ptr;
    g_handles[idx].kind = DX12_HANDLE_NONE;
    g_handles[idx].gen = 0;
    g_handles[idx].ptr = NULL;
    return ptr;
}

/* --------------------------------------------------------------------------
 * Adapter Filtering & FNV-1a-64 Identity (rejects WARP / software adapters)
 * -------------------------------------------------------------------------- */

static int d3d12_is_warp_or_software(const DXGI_ADAPTER_DESC1 *desc1) {
    if (!desc1) return 1;
    if (desc1->Flags & DXGI_ADAPTER_FLAG_SOFTWARE) return 1;
    if (desc1->VendorId == 0x1414u && (desc1->DeviceId == 0x008Cu || desc1->DeviceId == 0x008Du)) {
        return 1;
    }
    return 0;
}

static uint64_t d3d12_hash_u32(uint64_t hash, uint32_t value) {
    hash ^= value;
    return hash * UINT64_C(1099511628211);
}

static int64_t d3d12_compute_adapter_identity(const DXGI_ADAPTER_DESC1 *desc) {
    uint64_t hash = UINT64_C(1469598103934665603);
    if (!desc || d3d12_is_warp_or_software(desc)) return 0;
    hash = d3d12_hash_u32(hash, desc->VendorId);
    hash = d3d12_hash_u32(hash, desc->DeviceId);
    hash = d3d12_hash_u32(hash, desc->SubSysId);
    hash = d3d12_hash_u32(hash, desc->Revision);
    hash = d3d12_hash_u32(hash, desc->AdapterLuid.LowPart);
    hash = d3d12_hash_u32(hash, (uint32_t)desc->AdapterLuid.HighPart);
    hash &= ((uint64_t)INT64_MAX >> 3);
    if (hash == 0) hash = 1;
    return (int64_t)hash;
}

static int d3d12_enumerate_hardware_adapter(int64_t target_idx, IDXGIAdapter1 **out_adapter,
                                            DXGI_ADAPTER_DESC1 *out_desc, int64_t *out_count) {
    IDXGIFactory1 *factory = NULL;
    HRESULT hr;
    UINT raw_idx = 0;
    int64_t hw_count = 0;
    IDXGIAdapter1 *found = NULL;
    DXGI_ADAPTER_DESC1 found_desc;

    if (out_adapter) *out_adapter = NULL;
    if (out_count) *out_count = 0;
    memset(&found_desc, 0, sizeof(found_desc));

    if (!d3d12_ensure_runtime()) return 0;

    hr = g_CreateDXGIFactory1(&IID_IDXGIFactory1, (void **)&factory);
    if (FAILED(hr) || !factory) {
        d3d12_set_error("CreateDXGIFactory1 failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }

    for (raw_idx = 0; ; raw_idx++) {
        IDXGIAdapter1 *adapter = NULL;
        DXGI_ADAPTER_DESC1 desc;
        ID3D12Device *probe_dev = NULL;
        hr = IDXGIFactory1_EnumAdapters1(factory, raw_idx, &adapter);
        if (hr == DXGI_ERROR_NOT_FOUND) break;
        if (FAILED(hr) || !adapter) continue;
        memset(&desc, 0, sizeof(desc));
        if (SUCCEEDED(IDXGIAdapter1_GetDesc1(adapter, &desc)) && !d3d12_is_warp_or_software(&desc)) {
            /* Verify the adapter actually supports D3D12 hardware device creation. */
            if (SUCCEEDED(g_D3D12CreateDevice((IUnknown *)adapter, D3D_FEATURE_LEVEL_11_0,
                                              &IID_ID3D12Device, (void **)&probe_dev)) && probe_dev) {
                ID3D12Device_Release(probe_dev);
                if (out_adapter && hw_count == target_idx && !found) {
                    found = adapter;
                    found_desc = desc;
                    adapter = NULL;
                }
                hw_count++;
            }
        }
        if (adapter) IDXGIAdapter1_Release(adapter);
    }

    IDXGIFactory1_Release(factory);
    if (out_count) *out_count = hw_count;
    if (out_adapter) {
        *out_adapter = found;
        if (out_desc && found) *out_desc = found_desc;
        return found ? 1 : 0;
    }
    return 1;
}

/* --------------------------------------------------------------------------
 * Internal D3D12 Helpers (Heap, Buffer, Command Execution, Barriers)
 * -------------------------------------------------------------------------- */

static void d3d12_fill_heap_props(D3D12_HEAP_PROPERTIES *hp, D3D12_HEAP_TYPE type) {
    memset(hp, 0, sizeof(*hp));
    hp->Type = type;
    hp->CPUPageProperty = D3D12_CPU_PAGE_PROPERTY_UNKNOWN;
    hp->MemoryPoolPreference = D3D12_MEMORY_POOL_UNKNOWN;
    hp->CreationNodeMask = 1;
    hp->VisibleNodeMask = 1;
}

static void d3d12_fill_buffer_desc(D3D12_RESOURCE_DESC *desc, uint64_t size_bytes, D3D12_RESOURCE_FLAGS flags) {
    memset(desc, 0, sizeof(*desc));
    desc->Dimension = D3D12_RESOURCE_DIMENSION_BUFFER;
    desc->Alignment = 0;
    desc->Width = size_bytes;
    desc->Height = 1;
    desc->DepthOrArraySize = 1;
    desc->MipLevels = 1;
    desc->Format = DXGI_FORMAT_UNKNOWN;
    desc->SampleDesc.Count = 1;
    desc->SampleDesc.Quality = 0;
    desc->Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    desc->Flags = flags;
}

static HRESULT d3d12_create_committed_buffer(ID3D12Device *device, D3D12_HEAP_TYPE heap_type,
                                             uint64_t size_bytes, D3D12_RESOURCE_FLAGS flags,
                                             D3D12_RESOURCE_STATES initial_state,
                                             ID3D12Resource **out_res) {
    D3D12_HEAP_PROPERTIES hp;
    D3D12_RESOURCE_DESC desc;
    d3d12_fill_heap_props(&hp, heap_type);
    d3d12_fill_buffer_desc(&desc, size_bytes, flags);
    return ID3D12Device_CreateCommittedResource(device, &hp, D3D12_HEAP_FLAG_NONE, &desc,
                                                initial_state, NULL, &IID_ID3D12Resource,
                                                (void **)out_res);
}

static int d3d12_wait_for_fence_value(ID3D12Fence *fence, HANDLE event_handle,
                                      uint64_t value, DWORD timeout_ms) {
    HRESULT hr;
    DWORD wait_res;
    if (!fence || !event_handle) return -1;
    if (ID3D12Fence_GetCompletedValue(fence) >= value) return 1;
    hr = ID3D12Fence_SetEventOnCompletion(fence, value, event_handle);
    if (FAILED(hr)) {
        d3d12_set_error("ID3D12Fence::SetEventOnCompletion failed (hr=0x%08lx)", (unsigned long)hr);
        return -1;
    }
    wait_res = WaitForSingleObject(event_handle, timeout_ms);
    if (wait_res == WAIT_OBJECT_0) {
        return (ID3D12Fence_GetCompletedValue(fence) >= value) ? 1 : -1;
    }
    if (wait_res == WAIT_TIMEOUT) return 0;
    return -1;
}

static int d3d12_execute_and_wait_with_submission_locked(D3d12DeviceState *ds,
                                                        int *submitted) {
    HRESULT hr;
    ID3D12CommandList *lists[1];
    uint64_t fence_val;

    hr = ID3D12GraphicsCommandList_Close(ds->cmd_list);
    if (FAILED(hr)) {
        d3d12_set_error("ID3D12GraphicsCommandList::Close failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }
    lists[0] = (ID3D12CommandList *)ds->cmd_list;
    ID3D12CommandQueue_ExecuteCommandLists(ds->queue, 1, lists);
    if (submitted) *submitted = 1;
    fence_val = ds->next_fence_value++;
    hr = ID3D12CommandQueue_Signal(ds->queue, ds->queue_fence, fence_val);
    if (FAILED(hr)) {
        d3d12_set_error("ID3D12CommandQueue::Signal failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }
    if (d3d12_wait_for_fence_value(ds->queue_fence, ds->queue_event, fence_val, 15000u) != 1) {
        d3d12_set_error("D3D12 GPU fence wait failed or timed out");
        return 0;
    }
    return 1;
}

static int d3d12_execute_and_wait_locked(D3d12DeviceState *ds) {
    return d3d12_execute_and_wait_with_submission_locked(ds, NULL);
}

static int d3d12_reset_cmd_list_locked(D3d12DeviceState *ds) {
    HRESULT hr;
    if (ds->compute_ticket) {
        d3d12_set_error("D3D12 compute ticket must retire before command recording");
        return 0;
    }
    if (ds->uncertain_cbv) {
        d3d12_set_error("D3D12 compute submission unresolved; destroy device before reuse");
        return 0;
    }
    hr = ID3D12CommandAllocator_Reset(ds->allocator);
    if (FAILED(hr)) {
        d3d12_set_error("ID3D12CommandAllocator::Reset failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }
    hr = ID3D12GraphicsCommandList_Reset(ds->cmd_list, ds->allocator, NULL);
    if (FAILED(hr)) {
        d3d12_set_error("ID3D12GraphicsCommandList::Reset failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }
    return 1;
}

static void d3d12_transition_buffer(ID3D12GraphicsCommandList *list, D3d12BufferState *buf,
                                    D3D12_RESOURCE_STATES target_state) {
    D3D12_RESOURCE_BARRIER barrier;
    if (!list || !buf || !buf->resource || buf->state == target_state) return;
    memset(&barrier, 0, sizeof(barrier));
    barrier.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION;
    barrier.Flags = D3D12_RESOURCE_BARRIER_FLAG_NONE;
    barrier.Transition.pResource = buf->resource;
    barrier.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    barrier.Transition.StateBefore = buf->state;
    barrier.Transition.StateAfter = target_state;
    ID3D12GraphicsCommandList_ResourceBarrier(list, 1, &barrier);
    buf->state = target_state;
}

/* --------------------------------------------------------------------------
 * Lifecycle & Hardware Adapter Enumeration
 * -------------------------------------------------------------------------- */

int64_t spl_d3d12_init(void) {
    d3d12_clear_error();
    return d3d12_ensure_runtime() ? 1 : 0;
}

int64_t spl_d3d12_is_available(void) {
    int64_t count = 0;
    if (!d3d12_ensure_runtime()) return 0;
    if (!d3d12_enumerate_hardware_adapter(0, NULL, NULL, &count)) return 0;
    return count > 0 ? 1 : 0;
}

int64_t spl_d3d12_adapter_count(void) {
    int64_t count = 0;
    if (!d3d12_ensure_runtime()) return 0;
    if (!d3d12_enumerate_hardware_adapter(0, NULL, NULL, &count)) return 0;
    return count;
}

int64_t spl_d3d12_enable_debug_layer(void) {
    ID3D12Debug *dbg = NULL;
    HRESULT hr;
    if (!d3d12_ensure_runtime()) return 0;
    if (!g_D3D12GetDebugInterface) {
        d3d12_set_error("D3D12GetDebugInterface not present");
        return 0;
    }
    hr = g_D3D12GetDebugInterface(&IID_ID3D12Debug, (void **)&dbg);
    if (FAILED(hr) || !dbg) {
        d3d12_set_error("D3D12GetDebugInterface failed (hr=0x%08lx)", (unsigned long)hr);
        return 0;
    }
    ID3D12Debug_EnableDebugLayer(dbg);
    ID3D12Debug_Release(dbg);
    g_debug_layer_enabled = 1;
    return 1;
}

int64_t spl_d3d12_debug_layer_enabled(void) {
    return g_debug_layer_enabled ? 1 : 0;
}

int64_t spl_d3d12_create_device(int64_t adapter_idx) {
    IDXGIAdapter1 *adapter = NULL;
    DXGI_ADAPTER_DESC1 desc;
    D3d12DeviceState *ds = NULL;
    D3D12_COMMAND_QUEUE_DESC qdesc;
    HRESULT hr;
    int64_t handle = 0;

    d3d12_clear_error();
    if (adapter_idx < 0 || !d3d12_ensure_runtime()) {
        d3d12_set_error("invalid adapter index or D3D12 runtime unavailable");
        return 0;
    }
    if (!d3d12_enumerate_hardware_adapter(adapter_idx, &adapter, &desc, NULL) || !adapter) {
        d3d12_set_error("no non-WARP hardware D3D12 adapter at index %lld", (long long)adapter_idx);
        return 0;
    }

    ds = (D3d12DeviceState *)calloc(1, sizeof(D3d12DeviceState));
    if (!ds) {
        IDXGIAdapter1_Release(adapter);
        return 0;
    }
    ds->next_fence_value = 1;
    ds->identity = d3d12_compute_adapter_identity(&desc);
    if (ds->identity <= 0) {
        d3d12_set_error("adapter rejected as software/WARP");
        goto fail;
    }
    if (WideCharToMultiByte(CP_UTF8, 0, desc.Description, -1, ds->adapter_name,
                            (int)sizeof(ds->adapter_name), NULL, NULL) <= 0) {
        snprintf(ds->adapter_name, sizeof(ds->adapter_name), "d3d12-adapter-%lld", (long long)ds->identity);
    }

    hr = g_D3D12CreateDevice((IUnknown *)adapter, D3D_FEATURE_LEVEL_11_0,
                             &IID_ID3D12Device, (void **)&ds->device);
    IDXGIAdapter1_Release(adapter);
    adapter = NULL;
    if (FAILED(hr) || !ds->device) {
        d3d12_set_error("D3D12CreateDevice failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    if (g_debug_layer_enabled) {
        ID3D12InfoQueue *iq = NULL;
        if (SUCCEEDED(ID3D12Device_QueryInterface(ds->device, &IID_ID3D12InfoQueue, (void **)&iq)) && iq) {
            ds->info_queue = iq;
        }
    }

    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Type = D3D12_COMMAND_LIST_TYPE_DIRECT;
    qdesc.Priority = D3D12_COMMAND_QUEUE_PRIORITY_NORMAL;
    qdesc.Flags = D3D12_COMMAND_QUEUE_FLAG_NONE;
    hr = ID3D12Device_CreateCommandQueue(ds->device, &qdesc, &IID_ID3D12CommandQueue, (void **)&ds->queue);
    if (FAILED(hr) || !ds->queue) {
        d3d12_set_error("CreateCommandQueue failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    hr = ID3D12Device_CreateCommandAllocator(ds->device, D3D12_COMMAND_LIST_TYPE_DIRECT,
                                             &IID_ID3D12CommandAllocator, (void **)&ds->allocator);
    if (FAILED(hr) || !ds->allocator) {
        d3d12_set_error("CreateCommandAllocator failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    hr = ID3D12Device_CreateCommandList(ds->device, 0, D3D12_COMMAND_LIST_TYPE_DIRECT,
                                        ds->allocator, NULL, &IID_ID3D12GraphicsCommandList,
                                        (void **)&ds->cmd_list);
    if (FAILED(hr) || !ds->cmd_list) {
        d3d12_set_error("CreateCommandList failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }
    ID3D12GraphicsCommandList_Close(ds->cmd_list);

    hr = ID3D12Device_CreateFence(ds->device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&ds->queue_fence);
    if (FAILED(hr) || !ds->queue_fence) {
        d3d12_set_error("CreateFence failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    ds->queue_event = CreateEventA(NULL, FALSE, FALSE, NULL);
    if (!ds->queue_event) {
        d3d12_set_error("CreateEventA failed");
        goto fail;
    }

    if (!d3d12_lock_enter()) goto fail;
    handle = d3d12_handle_alloc_locked(DX12_HANDLE_DEVICE, ds);
    ds->handle = handle;
    d3d12_lock_leave();
    if (handle <= 0) goto fail;
    return handle;

fail:
    if (adapter) IDXGIAdapter1_Release(adapter);
    if (ds) {
        if (ds->queue_event) CloseHandle(ds->queue_event);
        if (ds->queue_fence) ID3D12Fence_Release(ds->queue_fence);
        if (ds->cmd_list) ID3D12GraphicsCommandList_Release(ds->cmd_list);
        if (ds->allocator) ID3D12CommandAllocator_Release(ds->allocator);
        if (ds->queue) ID3D12CommandQueue_Release(ds->queue);
        if (ds->info_queue) ID3D12InfoQueue_Release(ds->info_queue);
        if (ds->device) ID3D12Device_Release(ds->device);
        free(ds);
    }
    return 0;
}

int64_t spl_d3d12_device_identity(int64_t dev) {
    D3d12DeviceState *ds;
    int64_t id = 0;
    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (ds) id = ds->identity;
    d3d12_lock_leave();
    return id;
}

int64_t spl_d3d12_device_name_into(int64_t dev, int64_t buf_ptr, int64_t cap) {
    D3d12DeviceState *ds;
    char *dst = (char *)(uintptr_t)buf_ptr;
    size_t len = 0;
    if (dev <= 0 || !dst || cap <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (ds) {
        len = strlen(ds->adapter_name);
        if (len >= (size_t)cap) len = (size_t)cap - 1u;
        memcpy(dst, ds->adapter_name, len);
        dst[len] = '\0';
    }
    d3d12_lock_leave();
    return (int64_t)len;
}

int64_t spl_d3d12_debug_error_count(int64_t dev) {
    D3d12DeviceState *ds;
    uint64_t count = 0;
    if (dev <= 0 || !d3d12_lock_enter()) return -1;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds) {
        d3d12_lock_leave();
        return -1;
    }
    if (ds->info_queue) {
        uint64_t n = ID3D12InfoQueue_GetNumStoredMessagesAllowedByRetrievalFilter(ds->info_queue);
        uint64_t i;
        for (i = 0; i < n; i++) {
            SIZE_T msg_len = 0;
            if (SUCCEEDED(ID3D12InfoQueue_GetMessage(ds->info_queue, i, NULL, &msg_len)) && msg_len >= sizeof(D3D12_MESSAGE)) {
                D3D12_MESSAGE *msg = (D3D12_MESSAGE *)malloc(msg_len);
                if (msg) {
                    if (SUCCEEDED(ID3D12InfoQueue_GetMessage(ds->info_queue, i, msg, &msg_len))) {
                        if (msg->Severity == D3D12_MESSAGE_SEVERITY_CORRUPTION ||
                            msg->Severity == D3D12_MESSAGE_SEVERITY_ERROR) {
                            count++;
                        }
                    }
                    free(msg);
                }
            }
        }
    }
    d3d12_lock_leave();
    return (int64_t)count;
}

int64_t spl_d3d12_destroy_device(int64_t dev) {
    D3d12DeviceState *ds;
    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (ds && ds->compute_ticket) {
        d3d12_set_error("D3D12 compute ticket must retire before device destruction");
        d3d12_lock_leave();
        return 0;
    }
    if (ds && ds->uncertain_cbv && SUCCEEDED(ID3D12Device_GetDeviceRemovedReason(ds->device))) {
        uint64_t target = ds->next_fence_value++;
        HRESULT hr = ID3D12CommandQueue_Signal(ds->queue, ds->queue_fence, target);
        uint64_t completed;
        if (SUCCEEDED(hr)) {
            d3d12_wait_for_fence_value(ds->queue_fence, ds->queue_event, target, 15000u);
        }
        /* A previous wait can still signal the shared event. Check the actual fence. */
        completed = ID3D12Fence_GetCompletedValue(ds->queue_fence);
        if ((FAILED(hr) || completed == UINT64_MAX || completed < target) &&
            SUCCEEDED(ID3D12Device_GetDeviceRemovedReason(ds->device))) {
            d3d12_set_error("D3D12 compute submission unresolved; retry device destruction");
            d3d12_lock_leave();
            return 0;
        }
    }
    ds = (D3d12DeviceState *)d3d12_handle_free_locked(dev, DX12_HANDLE_DEVICE);
    d3d12_lock_leave();
    if (!ds) return 0;
    if (ds->uncertain_cbv) ID3D12Resource_Release(ds->uncertain_cbv);
    if (ds->uncertain_uav) ID3D12Resource_Release(ds->uncertain_uav);
    if (ds->uncertain_pso) ID3D12PipelineState_Release(ds->uncertain_pso);
    if (ds->uncertain_root_sig) ID3D12RootSignature_Release(ds->uncertain_root_sig);
    if (ds->queue_event) CloseHandle(ds->queue_event);
    if (ds->queue_fence) ID3D12Fence_Release(ds->queue_fence);
    if (ds->cmd_list) ID3D12GraphicsCommandList_Release(ds->cmd_list);
    if (ds->allocator) ID3D12CommandAllocator_Release(ds->allocator);
    if (ds->queue) ID3D12CommandQueue_Release(ds->queue);
    if (ds->info_queue) ID3D12InfoQueue_Release(ds->info_queue);
    if (ds->device) ID3D12Device_Release(ds->device);
    free(ds);
    return 1;
}

int64_t spl_d3d12_last_error_into(int64_t buf_ptr, int64_t cap) {
    char *dst = (char *)(uintptr_t)buf_ptr;
    size_t len;
    if (!dst || cap <= 0) return 0;
    len = strlen(g_last_error);
    if (len >= (size_t)cap) len = (size_t)cap - 1u;
    memcpy(dst, g_last_error, len);
    dst[len] = '\0';
    return (int64_t)len;
}

/* --------------------------------------------------------------------------
 * GPU Buffers (Default UAV + Upload/Readback Staging)
 * -------------------------------------------------------------------------- */

int64_t spl_d3d12_alloc_rw_buffer(int64_t dev, int64_t byte_len) {
    D3d12DeviceState *ds;
    D3d12BufferState *bs = NULL;
    uint64_t aligned_bytes;
    HRESULT hr;
    int64_t handle = 0;

    if (dev <= 0 || byte_len <= 0) return 0;
    aligned_bytes = ((uint64_t)byte_len + 3u) & ~UINT64_C(3);
    if (!d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device) {
        d3d12_lock_leave();
        return 0;
    }

    bs = (D3d12BufferState *)calloc(1, sizeof(D3d12BufferState));
    if (!bs) {
        d3d12_lock_leave();
        return 0;
    }
    bs->dev_handle = dev;
    bs->byte_len = aligned_bytes;
    bs->state = D3D12_RESOURCE_STATE_UNORDERED_ACCESS;

    hr = d3d12_create_committed_buffer(ds->device, D3D12_HEAP_TYPE_DEFAULT, aligned_bytes,
                                       D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS,
                                       bs->state, &bs->resource);
    if (FAILED(hr) || !bs->resource) {
        d3d12_set_error("CreateCommittedResource(DEFAULT UAV) failed (hr=0x%08lx)", (unsigned long)hr);
        free(bs);
        d3d12_lock_leave();
        return 0;
    }

    handle = d3d12_handle_alloc_locked(DX12_HANDLE_BUFFER, bs);
    d3d12_lock_leave();
    if (handle <= 0) {
        ID3D12Resource_Release(bs->resource);
        free(bs);
        return 0;
    }
    return handle;
}

int64_t spl_d3d12_upload_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len) {
    D3d12DeviceState *ds;
    D3d12BufferState *bs;
    const void *src = (const void *)(uintptr_t)host_ptr;
    ID3D12Resource *upload_res = NULL;
    void *mapped = NULL;
    D3D12_RANGE read_range = {0, 0};
    HRESULT hr;
    int ok = 0;

    if (dev <= 0 || buf <= 0 || !src || byte_len <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    bs = (D3d12BufferState *)d3d12_handle_lookup_locked(buf, DX12_HANDLE_BUFFER);
    if (!ds || !bs || bs->dev_handle != dev || (uint64_t)byte_len > bs->byte_len) {
        d3d12_lock_leave();
        return 0;
    }

    hr = d3d12_create_committed_buffer(ds->device, D3D12_HEAP_TYPE_UPLOAD, (uint64_t)byte_len,
                                       D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_GENERIC_READ,
                                       &upload_res);
    if (FAILED(hr) || !upload_res) goto done;

    hr = ID3D12Resource_Map(upload_res, 0, &read_range, &mapped);
    if (FAILED(hr) || !mapped) goto done;
    memcpy(mapped, src, (size_t)byte_len);
    ID3D12Resource_Unmap(upload_res, 0, NULL);

    if (!d3d12_reset_cmd_list_locked(ds)) goto done;
    d3d12_transition_buffer(ds->cmd_list, bs, D3D12_RESOURCE_STATE_COPY_DEST);
    ID3D12GraphicsCommandList_CopyBufferRegion(ds->cmd_list, bs->resource, 0, upload_res, 0, (UINT64)byte_len);
    d3d12_transition_buffer(ds->cmd_list, bs, D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
    ok = d3d12_execute_and_wait_locked(ds);

done:
    if (upload_res) ID3D12Resource_Release(upload_res);
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_download_buffer(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len) {
    D3d12DeviceState *ds;
    D3d12BufferState *bs;
    void *dst = (void *)(uintptr_t)host_ptr;
    ID3D12Resource *rb_res = NULL;
    void *mapped = NULL;
    D3D12_RANGE read_range;
    D3D12_RANGE write_range = {0, 0};
    HRESULT hr;
    int ok = 0;

    if (dev <= 0 || buf <= 0 || !dst || byte_len <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    bs = (D3d12BufferState *)d3d12_handle_lookup_locked(buf, DX12_HANDLE_BUFFER);
    if (!ds || !bs || bs->dev_handle != dev || (uint64_t)byte_len > bs->byte_len) {
        d3d12_lock_leave();
        return 0;
    }

    hr = d3d12_create_committed_buffer(ds->device, D3D12_HEAP_TYPE_READBACK, (uint64_t)byte_len,
                                       D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_COPY_DEST,
                                       &rb_res);
    if (FAILED(hr) || !rb_res) goto done;

    if (!d3d12_reset_cmd_list_locked(ds)) goto done;
    d3d12_transition_buffer(ds->cmd_list, bs, D3D12_RESOURCE_STATE_COPY_SOURCE);
    ID3D12GraphicsCommandList_CopyBufferRegion(ds->cmd_list, rb_res, 0, bs->resource, 0, (UINT64)byte_len);
    d3d12_transition_buffer(ds->cmd_list, bs, D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
    if (!d3d12_execute_and_wait_locked(ds)) goto done;

    read_range.Begin = 0;
    read_range.End = (SIZE_T)byte_len;
    hr = ID3D12Resource_Map(rb_res, 0, &read_range, &mapped);
    if (FAILED(hr) || !mapped) goto done;
    memcpy(dst, mapped, (size_t)byte_len);
    ID3D12Resource_Unmap(rb_res, 0, &write_range);
    ok = 1;

done:
    if (rb_res) ID3D12Resource_Release(rb_res);
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_download_buffer_with_checksum(int64_t dev, int64_t buf, int64_t host_ptr, int64_t byte_len) {
    const uint32_t *words = (const uint32_t *)(uintptr_t)host_ptr;
    int64_t count = byte_len / 4;
    uint64_t sum = 0;
    int64_t i;
    if ((byte_len & 3) != 0 || !spl_d3d12_download_buffer(dev, buf, host_ptr, byte_len)) {
        return -1;
    }
    for (i = 0; i < count; i++) {
        sum += (uint64_t)words[i];
    }
    return (int64_t)(sum & (uint64_t)INT64_MAX);
}

int64_t spl_d3d12_copy_buffer(int64_t dev, int64_t dst_buf, int64_t src_buf, int64_t byte_len) {
    D3d12DeviceState *ds;
    D3d12BufferState *dst_bs;
    D3d12BufferState *src_bs;
    int ok = 0;

    if (dev <= 0 || dst_buf <= 0 || src_buf <= 0 || dst_buf == src_buf || byte_len <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    dst_bs = (D3d12BufferState *)d3d12_handle_lookup_locked(dst_buf, DX12_HANDLE_BUFFER);
    src_bs = (D3d12BufferState *)d3d12_handle_lookup_locked(src_buf, DX12_HANDLE_BUFFER);
    if (!ds || !dst_bs || !src_bs || dst_bs->dev_handle != dev || src_bs->dev_handle != dev ||
        (uint64_t)byte_len > dst_bs->byte_len || (uint64_t)byte_len > src_bs->byte_len) {
        d3d12_lock_leave();
        return 0;
    }

    if (d3d12_reset_cmd_list_locked(ds)) {
        d3d12_transition_buffer(ds->cmd_list, src_bs, D3D12_RESOURCE_STATE_COPY_SOURCE);
        d3d12_transition_buffer(ds->cmd_list, dst_bs, D3D12_RESOURCE_STATE_COPY_DEST);
        ID3D12GraphicsCommandList_CopyBufferRegion(ds->cmd_list, dst_bs->resource, 0,
                                                   src_bs->resource, 0, (UINT64)byte_len);
        d3d12_transition_buffer(ds->cmd_list, src_bs, D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
        d3d12_transition_buffer(ds->cmd_list, dst_bs, D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
        ok = d3d12_execute_and_wait_locked(ds);
    }
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_free_buffer(int64_t buf) {
    D3d12BufferState *bs;
    if (buf <= 0 || !d3d12_lock_enter()) return 0;
    bs = (D3d12BufferState *)d3d12_handle_free_locked(buf, DX12_HANDLE_BUFFER);
    d3d12_lock_leave();
    if (!bs) return 0;
    if (bs->resource) ID3D12Resource_Release(bs->resource);
    free(bs);
    return 1;
}

/* --------------------------------------------------------------------------
 * Compute Shader Compilation (DXIL/DXBC bytecode or HLSL) & Dispatch (u0 + b0)
 * -------------------------------------------------------------------------- */

int64_t spl_d3d12_compile_cs(int64_t dev, int64_t code_ptr, int64_t code_len,
                             int64_t entry_ptr, int64_t entry_len) {
    D3d12DeviceState *ds;
    const uint8_t *code = (const uint8_t *)(uintptr_t)code_ptr;
    const char *entry_raw = (const char *)(uintptr_t)entry_ptr;
    char entry_buf[128];
    ID3DBlob *compiled_blob = NULL;
    ID3DBlob *err_blob = NULL;
    ID3DBlob *rs_blob = NULL;
    const void *bc_ptr = NULL;
    SIZE_T bc_len = 0;
    D3D12_ROOT_PARAMETER params[2];
    D3D12_ROOT_SIGNATURE_DESC rs_desc;
    D3D12_COMPUTE_PIPELINE_STATE_DESC pso_desc;
    D3d12ComputeShaderState *cs = NULL;
    HRESULT hr;
    int is_dxbc_or_dxil = 0;
    int64_t handle = 0;

    if (dev <= 0 || !code || code_len <= 0) return 0;
    if (code_len >= 4) {
        uint32_t magic = 0;
        memcpy(&magic, code, 4);
        if (magic == DX12_DXBC_MAGIC) is_dxbc_or_dxil = 1;
    }

    if (is_dxbc_or_dxil) {
        bc_ptr = code;
        bc_len = (SIZE_T)code_len;
    } else {
        size_t copy_len;
        if (!entry_raw || entry_len <= 0 || !d3d12_ensure_compiler()) return 0;
        copy_len = (size_t)entry_len;
        if (copy_len >= sizeof(entry_buf)) copy_len = sizeof(entry_buf) - 1u;
        memcpy(entry_buf, entry_raw, copy_len);
        entry_buf[copy_len] = '\0';

        hr = g_D3DCompile(code, (SIZE_T)code_len, "spl_d3d12.hlsl", NULL, NULL,
                          entry_buf, "cs_5_0", 0, 0, &compiled_blob, &err_blob);
        if (FAILED(hr) || !compiled_blob) {
            if (err_blob) {
                d3d12_set_error("D3DCompile failed: %s", (const char *)ID3D10Blob_GetBufferPointer(err_blob));
                ID3D10Blob_Release(err_blob);
            } else {
                d3d12_set_error("D3DCompile failed (hr=0x%08lx)", (unsigned long)hr);
            }
            return 0;
        }
        if (err_blob) {
            ID3D10Blob_Release(err_blob);
            err_blob = NULL;
        }
        bc_ptr = ID3D10Blob_GetBufferPointer(compiled_blob);
        bc_len = ID3D10Blob_GetBufferSize(compiled_blob);
    }

    /* Root signature: param 0 = root UAV u0, param 1 = root CBV b0 */
    memset(params, 0, sizeof(params));
    params[0].ParameterType = D3D12_ROOT_PARAMETER_TYPE_UAV;
    params[0].Descriptor.ShaderRegister = 0;
    params[0].Descriptor.RegisterSpace = 0;
    params[0].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL;

    params[1].ParameterType = D3D12_ROOT_PARAMETER_TYPE_CBV;
    params[1].Descriptor.ShaderRegister = 0;
    params[1].Descriptor.RegisterSpace = 0;
    params[1].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL;

    memset(&rs_desc, 0, sizeof(rs_desc));
    rs_desc.NumParameters = 2;
    rs_desc.pParameters = params;
    rs_desc.Flags = D3D12_ROOT_SIGNATURE_FLAG_NONE;

    hr = g_D3D12SerializeRootSignature(&rs_desc, D3D_ROOT_SIGNATURE_VERSION_1, &rs_blob, &err_blob);
    if (FAILED(hr) || !rs_blob) {
        if (err_blob) {
            d3d12_set_error("D3D12SerializeRootSignature failed: %s",
                            (const char *)ID3D10Blob_GetBufferPointer(err_blob));
            ID3D10Blob_Release(err_blob);
        }
        if (compiled_blob) ID3D10Blob_Release(compiled_blob);
        return 0;
    }
    if (err_blob) ID3D10Blob_Release(err_blob);

    if (!d3d12_lock_enter()) {
        ID3D10Blob_Release(rs_blob);
        if (compiled_blob) ID3D10Blob_Release(compiled_blob);
        return 0;
    }
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device) {
        d3d12_lock_leave();
        ID3D10Blob_Release(rs_blob);
        if (compiled_blob) ID3D10Blob_Release(compiled_blob);
        return 0;
    }

    cs = (D3d12ComputeShaderState *)calloc(1, sizeof(D3d12ComputeShaderState));
    if (!cs) goto fail;
    cs->dev_handle = dev;

    hr = ID3D12Device_CreateRootSignature(ds->device, 0,
                                          ID3D10Blob_GetBufferPointer(rs_blob),
                                          ID3D10Blob_GetBufferSize(rs_blob),
                                          &IID_ID3D12RootSignature, (void **)&cs->root_sig);
    if (FAILED(hr) || !cs->root_sig) {
        d3d12_set_error("CreateRootSignature failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    memset(&pso_desc, 0, sizeof(pso_desc));
    pso_desc.pRootSignature = cs->root_sig;
    pso_desc.CS.pShaderBytecode = bc_ptr;
    pso_desc.CS.BytecodeLength = bc_len;

    hr = ID3D12Device_CreateComputePipelineState(ds->device, &pso_desc,
                                                 &IID_ID3D12PipelineState, (void **)&cs->pso);
    if (FAILED(hr) || !cs->pso) {
        d3d12_set_error("CreateComputePipelineState failed (hr=0x%08lx)", (unsigned long)hr);
        goto fail;
    }

    handle = d3d12_handle_alloc_locked(DX12_HANDLE_CS, cs);
    if (handle <= 0) goto fail;

    d3d12_lock_leave();
    ID3D10Blob_Release(rs_blob);
    if (compiled_blob) ID3D10Blob_Release(compiled_blob);
    return handle;

fail:
    if (cs) {
        if (cs->pso) ID3D12PipelineState_Release(cs->pso);
        if (cs->root_sig) ID3D12RootSignature_Release(cs->root_sig);
        free(cs);
    }
    d3d12_lock_leave();
    ID3D10Blob_Release(rs_blob);
    if (compiled_blob) ID3D10Blob_Release(compiled_blob);
    return 0;
}

int64_t spl_d3d12_destroy_cs(int64_t cs_handle) {
    D3d12ComputeShaderState *cs;
    if (cs_handle <= 0 || !d3d12_lock_enter()) return 0;
    cs = (D3d12ComputeShaderState *)d3d12_handle_free_locked(cs_handle, DX12_HANDLE_CS);
    d3d12_lock_leave();
    if (!cs) return 0;
    if (cs->pso) ID3D12PipelineState_Release(cs->pso);
    if (cs->root_sig) ID3D12RootSignature_Release(cs->root_sig);
    free(cs);
    return 1;
}

static int64_t d3d12_dispatch_uav_cbv(int64_t dev, int64_t cs_handle, int64_t uav0_buf,
                                   int64_t cbuf_ptr, int64_t cbuf_len,
                                   int64_t gx, int64_t gy, int64_t gz, int ticketed) {
    D3d12DeviceState *ds;
    D3d12ComputeShaderState *cs;
    D3d12BufferState *uav_bs;
    const void *cbuf_src = (const void *)(uintptr_t)cbuf_ptr;
    ID3D12Resource *cbv_res = NULL;
    uint64_t cbv_size = 256u;
    void *mapped = NULL;
    D3D12_RANGE read_range = {0, 0};
    D3D12_RESOURCE_BARRIER uav_barrier;
    HRESULT hr;
    int ok = 0;
    int submitted = 0;
    D3d12Submission *ticket = NULL;
    int64_t result = 0;

    if (dev <= 0 || cs_handle <= 0 || uav0_buf <= 0 || gx <= 0 || gy <= 0 || gz <= 0) return 0;
    if (ticketed && (gx > D3D12_CS_DISPATCH_MAX_THREAD_GROUPS_PER_DIMENSION ||
                     gy > D3D12_CS_DISPATCH_MAX_THREAD_GROUPS_PER_DIMENSION ||
                     gz > D3D12_CS_DISPATCH_MAX_THREAD_GROUPS_PER_DIMENSION)) return 0;
    if (cbuf_len < 0 || cbuf_len > SPL_D3D12_CBUF_MAX_BYTES) return 0;
    if (cbuf_len > 0 && !cbuf_src) return 0;
    if (cbuf_len > 0) {
        cbv_size = ((uint64_t)cbuf_len + 255u) & ~UINT64_C(255);
    }

    if (!d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    cs = (D3d12ComputeShaderState *)d3d12_handle_lookup_locked(cs_handle, DX12_HANDLE_CS);
    uav_bs = (D3d12BufferState *)d3d12_handle_lookup_locked(uav0_buf, DX12_HANDLE_BUFFER);
    if (!ds || !cs || !uav_bs || ds->compute_ticket || ds->uncertain_cbv ||
        cs->dev_handle != dev || uav_bs->dev_handle != dev) {
        d3d12_lock_leave();
        return 0;
    }
    if (ticketed) {
        if (ds->in_batch || g_next_sub_id == INT64_MAX || ds->next_fence_value == UINT64_MAX) goto done;
        ticket = calloc(1, sizeof(*ticket));
        if (!ticket) goto done;
    }

    hr = d3d12_create_committed_buffer(ds->device, D3D12_HEAP_TYPE_UPLOAD, cbv_size,
                                       D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_GENERIC_READ,
                                       &cbv_res);
    if (FAILED(hr) || !cbv_res) goto done;

    hr = ID3D12Resource_Map(cbv_res, 0, &read_range, &mapped);
    if (FAILED(hr) || !mapped) goto done;
    memset(mapped, 0, (size_t)cbv_size);
    if (cbuf_len > 0) memcpy(mapped, cbuf_src, (size_t)cbuf_len);
    ID3D12Resource_Unmap(cbv_res, 0, NULL);

    if (!d3d12_reset_cmd_list_locked(ds)) goto done;
    d3d12_transition_buffer(ds->cmd_list, uav_bs, D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
    ID3D12GraphicsCommandList_SetComputeRootSignature(ds->cmd_list, cs->root_sig);
    ID3D12GraphicsCommandList_SetPipelineState(ds->cmd_list, cs->pso);
    ID3D12GraphicsCommandList_SetComputeRootUnorderedAccessView(
        ds->cmd_list, 0, ID3D12Resource_GetGPUVirtualAddress(uav_bs->resource));
    ID3D12GraphicsCommandList_SetComputeRootConstantBufferView(
        ds->cmd_list, 1, ID3D12Resource_GetGPUVirtualAddress(cbv_res));
    ID3D12GraphicsCommandList_Dispatch(ds->cmd_list, (UINT)gx, (UINT)gy, (UINT)gz);

    memset(&uav_barrier, 0, sizeof(uav_barrier));
    uav_barrier.Type = D3D12_RESOURCE_BARRIER_TYPE_UAV;
    uav_barrier.UAV.pResource = uav_bs->resource;
    ID3D12GraphicsCommandList_ResourceBarrier(ds->cmd_list, 1, &uav_barrier);

    if (ticket) {
        ID3D12CommandList *lists[] = {(ID3D12CommandList *)ds->cmd_list};
        if (FAILED(ID3D12GraphicsCommandList_Close(ds->cmd_list))) goto done;
        ticket->id = g_next_sub_id++;
        ticket->compute_owner = ds;
        ticket->fence = ds->queue_fence;
        ticket->cbv = cbv_res;
        ticket->uav = uav_bs->resource;
        ticket->pso = cs->pso;
        ticket->root_sig = cs->root_sig;
        ID3D12Fence_AddRef(ticket->fence);
        ID3D12Resource_AddRef(ticket->uav);
        ID3D12PipelineState_AddRef(ticket->pso);
        ID3D12RootSignature_AddRef(ticket->root_sig);
        cbv_res = NULL;
        ds->compute_ticket = ticket->id;
        ticket->next = g_submissions;
        g_submissions = ticket;
        ID3D12CommandQueue_ExecuteCommandLists(ds->queue, 1, lists);
        ticket->target_value = ds->next_fence_value++;
        hr = ID3D12CommandQueue_Signal(ds->queue, ticket->fence, ticket->target_value);
        ticket->phase = SUCCEEDED(hr) ? SPL_D3D12_SUBMISSION_SUBMITTED : SPL_D3D12_SUBMISSION_UNKNOWN;
        result = ticket->id;
        ticket = NULL;
        goto done;
    }

    ok = d3d12_execute_and_wait_with_submission_locked(ds, &submitted);
    if (ok && (ID3D12Fence_GetCompletedValue(ds->queue_fence) == UINT64_MAX ||
               FAILED(ID3D12Device_GetDeviceRemovedReason(ds->device)))) {
        d3d12_set_error("D3D12 device removed during compute dispatch");
        ok = 0;
    }
    if (submitted && !ok) {
        /* Caller-owned handles may be freed while completion is unresolved. */
        ds->uncertain_cbv = cbv_res;
        cbv_res = NULL;
        ds->uncertain_uav = uav_bs->resource;
        ID3D12Resource_AddRef(ds->uncertain_uav);
        ds->uncertain_pso = cs->pso;
        ID3D12PipelineState_AddRef(ds->uncertain_pso);
        ds->uncertain_root_sig = cs->root_sig;
        ID3D12RootSignature_AddRef(ds->uncertain_root_sig);
    }
    result = ok ? 1 : 0;

done:
    free(ticket);
    if (cbv_res) ID3D12Resource_Release(cbv_res);
    d3d12_lock_leave();
    return result;
}

int64_t spl_d3d12_dispatch_uav_cbv(int64_t dev, int64_t cs, int64_t uav0_buf,
                                  int64_t cbuf_ptr, int64_t cbuf_len, int64_t gx, int64_t gy, int64_t gz) {
    return d3d12_dispatch_uav_cbv(dev, cs, uav0_buf, cbuf_ptr, cbuf_len, gx, gy, gz, 0);
}

int64_t spl_d3d12_submit_compute_uav_cbv(int64_t dev, int64_t cs, int64_t uav0_buf,
                                         int64_t cbuf_ptr, int64_t cbuf_len, int64_t gx, int64_t gy, int64_t gz) {
    return d3d12_dispatch_uav_cbv(dev, cs, uav0_buf, cbuf_ptr, cbuf_len, gx, gy, gz, 1);
}

/* --------------------------------------------------------------------------
 * Submission Fence Lifecycle
 * -------------------------------------------------------------------------- */

static int d3d12_sub_was_retired_locked(int64_t id) {
    uint32_t i;
    for (i = 0; i < DX12_RETIRED_ID_CACHE; i++) {
        if (g_retired_sub_ids[i] == id) return 1;
    }
    return 0;
}

static D3d12Submission *d3d12_sub_find_locked(int64_t id) {
    D3d12Submission *cur = g_submissions;
    while (cur) {
        if (cur->id == id) return cur;
        cur = cur->next;
    }
    return NULL;
}

int64_t spl_d3d12_begin_batch(int64_t dev) {
    D3d12DeviceState *ds;
    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || ds->uncertain_cbv || ds->compute_ticket) {
        d3d12_lock_leave();
        return 0;
    }
    ds->in_batch = 1;
    d3d12_lock_leave();
    return 1;
}

int64_t spl_d3d12_submit_batch(int64_t dev) {
    D3d12DeviceState *ds;
    D3d12Submission *sub = NULL;
    uint64_t target_val;
    HRESULT hr;
    int64_t id = 0;

    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || ds->uncertain_cbv || ds->compute_ticket || !ds->queue || !ds->queue_fence ||
        g_next_sub_id == INT64_MAX || ds->next_fence_value == UINT64_MAX) {
        d3d12_lock_leave();
        return 0;
    }
    ds->in_batch = 0;

    sub = (D3d12Submission *)calloc(1, sizeof(D3d12Submission));
    if (!sub) {
        d3d12_lock_leave();
        return 0;
    }
    target_val = ds->next_fence_value++;
    hr = ID3D12CommandQueue_Signal(ds->queue, ds->queue_fence, target_val);
    if (FAILED(hr)) {
        free(sub);
        d3d12_lock_leave();
        return 0;
    }
    ID3D12Fence_AddRef(ds->queue_fence);
    id = g_next_sub_id++;
    sub->id = id;
    sub->phase = SPL_D3D12_SUBMISSION_SUBMITTED;
    sub->fence = ds->queue_fence;
    sub->target_value = target_val;
    sub->next = g_submissions;
    g_submissions = sub;
    d3d12_lock_leave();
    return id;
}

static int d3d12_observe_submission_locked(D3d12Submission *sub) {
    D3d12DeviceState *owner = sub->compute_owner;
    if (owner && (sub->phase == SPL_D3D12_SUBMISSION_UNKNOWN ||
                  sub->phase == SPL_D3D12_SUBMISSION_SUBMITTED) &&
        FAILED(ID3D12Device_GetDeviceRemovedReason(owner->device))) {
        sub->phase = SPL_D3D12_SUBMISSION_DEVICE_LOST;
    }
    if (sub->phase == SPL_D3D12_SUBMISSION_UNKNOWN &&
        owner->next_fence_value != UINT64_MAX) {
        uint64_t target = owner->next_fence_value++;
        if (SUCCEEDED(ID3D12CommandQueue_Signal(owner->queue, sub->fence, target))) {
            sub->target_value = target;
            sub->phase = SPL_D3D12_SUBMISSION_SUBMITTED;
        }
    }
    if (sub->phase == SPL_D3D12_SUBMISSION_SUBMITTED) {
        uint64_t completed = ID3D12Fence_GetCompletedValue(sub->fence);
        if (completed == UINT64_MAX) {
            sub->phase = SPL_D3D12_SUBMISSION_DEVICE_LOST;
        } else if (completed >= sub->target_value) {
            sub->phase = SPL_D3D12_SUBMISSION_GPU_FINISHED;
        }
    }
    return sub->phase;
}

int64_t spl_d3d12_poll_submission(int64_t sub_id) {
    D3d12Submission *sub;
    int phase;
    if (sub_id <= 0 || !d3d12_lock_enter()) return -1;
    if (d3d12_sub_was_retired_locked(sub_id)) {
        d3d12_lock_leave();
        return SPL_D3D12_SUBMISSION_RETIRED;
    }
    sub = d3d12_sub_find_locked(sub_id);
    if (!sub) {
        d3d12_lock_leave();
        return -1;
    }
    phase = d3d12_observe_submission_locked(sub);
    d3d12_lock_leave();
    return phase;
}

int64_t spl_d3d12_wait_submission(int64_t sub_id) {
    D3d12Submission *sub;
    ID3D12Fence *fence = NULL;
    uint64_t target = 0;
    HANDLE ev = NULL;
    int phase;
    if (sub_id <= 0 || !d3d12_lock_enter()) return -1;
    if (d3d12_sub_was_retired_locked(sub_id)) {
        d3d12_lock_leave();
        return SPL_D3D12_SUBMISSION_RETIRED;
    }
    sub = d3d12_sub_find_locked(sub_id);
    if (!sub || !sub->fence) {
        d3d12_lock_leave();
        return -1;
    }
    phase = d3d12_observe_submission_locked(sub);
    if (phase != SPL_D3D12_SUBMISSION_SUBMITTED) {
        if (phase == SPL_D3D12_SUBMISSION_GPU_FINISHED) {
            sub->phase = SPL_D3D12_SUBMISSION_COMPLETED;
            phase = sub->phase;
        }
        d3d12_lock_leave();
        return phase;
    }
    fence = sub->fence;
    target = sub->target_value;
    ID3D12Fence_AddRef(fence);
    d3d12_lock_leave();

    ev = CreateEventA(NULL, FALSE, FALSE, NULL);
    d3d12_wait_for_fence_value(fence, ev, target, 15000u);
    if (ev) CloseHandle(ev);
    ID3D12Fence_Release(fence);
    if (!d3d12_lock_enter()) return -1;
    sub = d3d12_sub_find_locked(sub_id);
    if (!sub) {
        phase = d3d12_sub_was_retired_locked(sub_id) ? SPL_D3D12_SUBMISSION_RETIRED : -1;
        d3d12_lock_leave();
        return phase;
    }
    phase = d3d12_observe_submission_locked(sub);
    if (phase == SPL_D3D12_SUBMISSION_GPU_FINISHED) {
        sub->phase = SPL_D3D12_SUBMISSION_COMPLETED;
        phase = sub->phase;
    }
    d3d12_lock_leave();
    return phase == SPL_D3D12_SUBMISSION_SUBMITTED ? -1 : phase;
}

int64_t spl_d3d12_retire_submission(int64_t sub_id) {
    D3d12Submission **link;
    D3d12Submission *sub = NULL;
    if (sub_id <= 0 || !d3d12_lock_enter()) return -1;
    if (d3d12_sub_was_retired_locked(sub_id)) {
        d3d12_lock_leave();
        return SPL_D3D12_SUBMISSION_RETIRED;
    }
    link = &g_submissions;
    while (*link) {
        if ((*link)->id == sub_id) {
            sub = *link;
            int phase = d3d12_observe_submission_locked(sub);
            if (phase == SPL_D3D12_SUBMISSION_SUBMITTED || phase == SPL_D3D12_SUBMISSION_UNKNOWN) {
                d3d12_lock_leave();
                return phase;
            }
            *link = sub->next;
            break;
        }
        link = &(*link)->next;
    }
    if (!sub) {
        d3d12_lock_leave();
        return -1;
    }
    if (sub->compute_owner) {
        ID3D12Resource_Release(sub->cbv);
        ID3D12Resource_Release(sub->uav);
        ID3D12PipelineState_Release(sub->pso);
        ID3D12RootSignature_Release(sub->root_sig);
        sub->compute_owner->compute_ticket = 0;
    }
    if (sub->fence) ID3D12Fence_Release(sub->fence);
    free(sub);
    g_retired_sub_ids[g_retired_sub_cursor++ % DX12_RETIRED_ID_CACHE] = sub_id;
    d3d12_lock_leave();
    return SPL_D3D12_SUBMISSION_RETIRED;
}

/* --------------------------------------------------------------------------
 * Standalone Fences (ID3D12Fence + Win32 Event HANDLE)
 * -------------------------------------------------------------------------- */

int64_t spl_d3d12_fence_supported(int64_t dev) {
    D3d12DeviceState *ds;
    ID3D12Fence *probe = NULL;
    HRESULT hr;
    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device) {
        d3d12_lock_leave();
        return 0;
    }
    hr = ID3D12Device_CreateFence(ds->device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&probe);
    d3d12_lock_leave();
    if (SUCCEEDED(hr) && probe) {
        ID3D12Fence_Release(probe);
        return 1;
    }
    return 0;
}

int64_t spl_d3d12_create_fence(int64_t dev) {
    D3d12DeviceState *ds;
    D3d12FenceState *fs = NULL;
    HRESULT hr;
    int64_t handle = 0;

    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device || !ds->queue) {
        d3d12_lock_leave();
        return 0;
    }
    fs = (D3d12FenceState *)calloc(1, sizeof(D3d12FenceState));
    if (!fs) {
        d3d12_lock_leave();
        return 0;
    }
    fs->dev_handle = dev;
    fs->target_value = 1;
    hr = ID3D12Device_CreateFence(ds->device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&fs->fence);
    if (FAILED(hr) || !fs->fence) goto fail;

    hr = ID3D12CommandQueue_Signal(ds->queue, fs->fence, fs->target_value);
    if (FAILED(hr)) goto fail;

    handle = d3d12_handle_alloc_locked(DX12_HANDLE_FENCE, fs);
    if (handle <= 0) goto fail;
    d3d12_lock_leave();
    return handle;

fail:
    if (fs) {
        if (fs->fence) ID3D12Fence_Release(fs->fence);
        free(fs);
    }
    d3d12_lock_leave();
    return 0;
}

int64_t spl_d3d12_wait_fence(int64_t fence_handle, int64_t timeout_ms) {
    D3d12FenceState *fs;
    ID3D12Fence *fence = NULL;
    HANDLE ev = NULL;
    uint64_t target = 0;
    DWORD wait_ms;
    int r;

    if (fence_handle <= 0 || !d3d12_lock_enter()) return -1;
    fs = (D3d12FenceState *)d3d12_handle_lookup_locked(fence_handle, DX12_HANDLE_FENCE);
    if (!fs || !fs->fence) {
        d3d12_lock_leave();
        return -1;
    }
    fence = fs->fence;
    target = fs->target_value;
    ID3D12Fence_AddRef(fence);
    d3d12_lock_leave();

    if (ID3D12Fence_GetCompletedValue(fence) >= target) {
        ID3D12Fence_Release(fence);
        return 1;
    }
    ev = CreateEventA(NULL, FALSE, FALSE, NULL);
    if (!ev) {
        ID3D12Fence_Release(fence);
        return -1;
    }
    wait_ms = (timeout_ms < 0) ? INFINITE : (DWORD)timeout_ms;
    r = d3d12_wait_for_fence_value(fence, ev, target, wait_ms);
    CloseHandle(ev);
    ID3D12Fence_Release(fence);
    return r;
}

int64_t spl_d3d12_destroy_fence(int64_t fence_handle) {
    D3d12FenceState *fs;
    if (fence_handle <= 0 || !d3d12_lock_enter()) return 0;
    fs = (D3d12FenceState *)d3d12_handle_free_locked(fence_handle, DX12_HANDLE_FENCE);
    d3d12_lock_leave();
    if (!fs) return 0;
    if (fs->fence) ID3D12Fence_Release(fs->fence);
    free(fs);
    return 1;
}

/* --------------------------------------------------------------------------
 * Hardware GPU Timestamp Queries (ID3D12QueryHeap TIMESTAMP)
 * -------------------------------------------------------------------------- */

int64_t spl_d3d12_scale_timestamp_ns(int64_t t0_arg, int64_t t1_arg,
                                     int64_t freq_arg, int64_t disjoint) {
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

int64_t spl_d3d12_timestamp_queries_supported(int64_t dev) {
    D3d12DeviceState *ds;
    UINT64 freq = 0;
    D3D12_QUERY_HEAP_DESC qhd;
    ID3D12QueryHeap *qh = NULL;
    HRESULT hr;
    int ok = 0;

    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device || !ds->queue) {
        d3d12_lock_leave();
        return 0;
    }
    hr = ID3D12CommandQueue_GetTimestampFrequency(ds->queue, &freq);
    if (SUCCEEDED(hr) && freq > 0) {
        memset(&qhd, 0, sizeof(qhd));
        qhd.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP;
        qhd.Count = 2;
        qhd.NodeMask = 0;
        hr = ID3D12Device_CreateQueryHeap(ds->device, &qhd, &IID_ID3D12QueryHeap, (void **)&qh);
        if (SUCCEEDED(hr) && qh) {
            ok = 1;
            ID3D12QueryHeap_Release(qh);
        }
    }
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_create_timestamp_query(int64_t dev) {
    D3d12DeviceState *ds;
    D3d12TimestampQueryState *ts = NULL;
    D3D12_QUERY_HEAP_DESC qhd;
    HRESULT hr;
    int64_t handle = 0;

    if (dev <= 0 || !d3d12_lock_enter()) return 0;
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(dev, DX12_HANDLE_DEVICE);
    if (!ds || !ds->device) {
        d3d12_lock_leave();
        return 0;
    }
    ts = (D3d12TimestampQueryState *)calloc(1, sizeof(D3d12TimestampQueryState));
    if (!ts) {
        d3d12_lock_leave();
        return 0;
    }
    ts->dev_handle = dev;
    memset(&qhd, 0, sizeof(qhd));
    qhd.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP;
    qhd.Count = 2;
    qhd.NodeMask = 0;
    hr = ID3D12Device_CreateQueryHeap(ds->device, &qhd, &IID_ID3D12QueryHeap, (void **)&ts->query_heap);
    if (FAILED(hr) || !ts->query_heap) goto fail;

    hr = d3d12_create_committed_buffer(ds->device, D3D12_HEAP_TYPE_READBACK, 16u,
                                       D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_COPY_DEST,
                                       &ts->readback_buf);
    if (FAILED(hr) || !ts->readback_buf) goto fail;

    handle = d3d12_handle_alloc_locked(DX12_HANDLE_TS_QUERY, ts);
    if (handle <= 0) goto fail;
    d3d12_lock_leave();
    return handle;

fail:
    if (ts) {
        if (ts->readback_buf) ID3D12Resource_Release(ts->readback_buf);
        if (ts->query_heap) ID3D12QueryHeap_Release(ts->query_heap);
        free(ts);
    }
    d3d12_lock_leave();
    return 0;
}

int64_t spl_d3d12_begin_timestamp_query(int64_t ts_q) {
    D3d12TimestampQueryState *ts;
    D3d12DeviceState *ds;
    int ok = 0;

    if (ts_q <= 0 || !d3d12_lock_enter()) return 0;
    ts = (D3d12TimestampQueryState *)d3d12_handle_lookup_locked(ts_q, DX12_HANDLE_TS_QUERY);
    if (ts) {
        ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(ts->dev_handle, DX12_HANDLE_DEVICE);
        if (ds && d3d12_reset_cmd_list_locked(ds)) {
            ID3D12GraphicsCommandList_EndQuery(ds->cmd_list, ts->query_heap,
                                               D3D12_QUERY_TYPE_TIMESTAMP, 0);
            if (d3d12_execute_and_wait_locked(ds)) {
                ts->state = 1;
                ok = 1;
            }
        }
    }
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_end_timestamp_query(int64_t ts_q) {
    D3d12TimestampQueryState *ts;
    D3d12DeviceState *ds;
    int ok = 0;

    if (ts_q <= 0 || !d3d12_lock_enter()) return 0;
    ts = (D3d12TimestampQueryState *)d3d12_handle_lookup_locked(ts_q, DX12_HANDLE_TS_QUERY);
    if (ts && ts->state == 1) {
        ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(ts->dev_handle, DX12_HANDLE_DEVICE);
        if (ds && d3d12_reset_cmd_list_locked(ds)) {
            ID3D12GraphicsCommandList_EndQuery(ds->cmd_list, ts->query_heap,
                                               D3D12_QUERY_TYPE_TIMESTAMP, 1);
            ID3D12GraphicsCommandList_ResolveQueryData(ds->cmd_list, ts->query_heap,
                                                       D3D12_QUERY_TYPE_TIMESTAMP, 0, 2,
                                                       ts->readback_buf, 0);
            if (d3d12_execute_and_wait_locked(ds)) {
                ts->state = 2;
                ok = 1;
            }
        }
    }
    d3d12_lock_leave();
    return ok ? 1 : 0;
}

int64_t spl_d3d12_resolve_timestamp_ns(int64_t ts_q, int64_t out_info_ptr) {
    D3d12TimestampQueryState *ts;
    D3d12DeviceState *ds;
    int64_t *out_info = (int64_t *)(uintptr_t)out_info_ptr;
    UINT64 freq = 0;
    uint64_t ticks[2] = {0, 0};
    void *mapped = NULL;
    D3D12_RANGE read_range = {0, 16};
    D3D12_RANGE write_range = {0, 0};
    HRESULT hr;

    if (out_info) {
        out_info[0] = 0;
        out_info[1] = 0;
        out_info[2] = 0;
        out_info[3] = 0;
    }
    if (ts_q <= 0 || !d3d12_lock_enter()) return -1;
    ts = (D3d12TimestampQueryState *)d3d12_handle_lookup_locked(ts_q, DX12_HANDLE_TS_QUERY);
    if (!ts || ts->state != 2) {
        d3d12_lock_leave();
        return -1;
    }
    ds = (D3d12DeviceState *)d3d12_handle_lookup_locked(ts->dev_handle, DX12_HANDLE_DEVICE);
    if (!ds || !ds->queue) {
        d3d12_lock_leave();
        return -1;
    }
    hr = ID3D12CommandQueue_GetTimestampFrequency(ds->queue, &freq);
    if (FAILED(hr) || freq == 0) {
        d3d12_lock_leave();
        return -1;
    }
    hr = ID3D12Resource_Map(ts->readback_buf, 0, &read_range, &mapped);
    if (FAILED(hr) || !mapped) {
        d3d12_lock_leave();
        return -1;
    }
    memcpy(ticks, mapped, sizeof(ticks));
    ID3D12Resource_Unmap(ts->readback_buf, 0, &write_range);
    d3d12_lock_leave();

    if (out_info) {
        out_info[0] = (int64_t)ticks[0];
        out_info[1] = (int64_t)ticks[1];
        out_info[2] = (int64_t)freq;
        out_info[3] = 0;
    }
    return spl_d3d12_scale_timestamp_ns((int64_t)ticks[0], (int64_t)ticks[1], (int64_t)freq, 0);
}

int64_t spl_d3d12_destroy_timestamp_query(int64_t ts_q) {
    D3d12TimestampQueryState *ts;
    if (ts_q <= 0 || !d3d12_lock_enter()) return 0;
    ts = (D3d12TimestampQueryState *)d3d12_handle_free_locked(ts_q, DX12_HANDLE_TS_QUERY);
    d3d12_lock_leave();
    if (!ts) return 0;
    if (ts->readback_buf) ID3D12Resource_Release(ts->readback_buf);
    if (ts->query_heap) ID3D12QueryHeap_Release(ts->query_heap);
    free(ts);
    return 1;
}
