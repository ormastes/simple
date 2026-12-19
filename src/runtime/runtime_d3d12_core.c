/* Minimal native DirectX 12 capsule for the core-C runtime lane. */

#include <stdint.h>
#include <stddef.h>
#include <limits.h>

int64_t rt_d3d12_scale_timestamp_ns(int64_t t0_arg, int64_t t1_arg,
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

#if defined(_WIN32)

#define COBJMACROS
#define CINTERFACE
#define INITGUID
#include <windows.h>
#include <initguid.h>
#include <d3d12.h>
#include <dxgi1_4.h>
#include <stdlib.h>
#include <string.h>

#define RT_D3D12_SUBMISSION_SUBMITTED    1
#define RT_D3D12_SUBMISSION_GPU_FINISHED 2
#define RT_D3D12_SUBMISSION_COMPLETED    3
#define RT_D3D12_SUBMISSION_RETIRED      4
#define RT_D3D12_RETIRED_ID_CACHE        256

typedef HRESULT(WINAPI *PFN_CREATE_DXGI_FACTORY1)(REFIID riid, void **ppFactory);

typedef struct RtD3d12Device {
    ID3D12Device *device;
    ID3D12CommandQueue *queue;
    ID3D12CommandAllocator *allocator;
    ID3D12GraphicsCommandList *cmd_list;
    ID3D12Fence *queue_fence;
    HANDLE queue_event;
    uint64_t next_fence_value;
    int64_t identity;
} RtD3d12Device;

typedef struct RtD3d12Fence {
    int64_t id;
    RtD3d12Device device;
    ID3D12Fence *fence;
    uint64_t target_value;
    struct RtD3d12Fence *next;
} RtD3d12Fence;

typedef struct RtD3d12TimestampQuery {
    int64_t id;
    RtD3d12Device device;
    ID3D12QueryHeap *query_heap;
    ID3D12Resource *readback_buf;
    int state; /* 0 = idle, 1 = begun, 2 = ended */
    struct RtD3d12TimestampQuery *next;
} RtD3d12TimestampQuery;

typedef struct RtD3d12Submission {
    int64_t id;
    int phase;
    RtD3d12Device device;
    ID3D12Fence *fence;
    uint64_t target_value;
    struct RtD3d12Submission *next;
} RtD3d12Submission;

static INIT_ONCE rt_d3d12_lock_once = INIT_ONCE_STATIC_INIT;
static CRITICAL_SECTION rt_d3d12_lock;

static INIT_ONCE rt_d3d12_driver_once = INIT_ONCE_STATIC_INIT;
static PFN_D3D12_CREATE_DEVICE rt_d3d12_create_device_fn = NULL;
static PFN_CREATE_DXGI_FACTORY1 rt_d3d12_create_dxgi_factory_fn = NULL;

static RtD3d12Fence *rt_d3d12_fences = NULL;
static int64_t rt_d3d12_next_fence_id = 1;
static RtD3d12TimestampQuery *rt_d3d12_ts_queries = NULL;
static int64_t rt_d3d12_next_ts_id = 1;
static RtD3d12Submission *rt_d3d12_submissions = NULL;
static int64_t rt_d3d12_next_submission_id = 1;
static int64_t rt_d3d12_retired_ids[RT_D3D12_RETIRED_ID_CACHE];
static uint32_t rt_d3d12_retired_cursor = 0;

static BOOL CALLBACK rt_d3d12_init_lock(PINIT_ONCE once, PVOID parameter, PVOID *context) {
    (void)once;
    (void)parameter;
    (void)context;
    InitializeCriticalSection(&rt_d3d12_lock);
    return TRUE;
}

static int rt_d3d12_enter(void) {
    if (!InitOnceExecuteOnce(&rt_d3d12_lock_once, rt_d3d12_init_lock, NULL, NULL)) return 0;
    EnterCriticalSection(&rt_d3d12_lock);
    return 1;
}

static void rt_d3d12_leave(void) {
    LeaveCriticalSection(&rt_d3d12_lock);
}

static BOOL CALLBACK rt_d3d12_load_driver(PINIT_ONCE once, PVOID parameter, PVOID *context) {
    HMODULE d3d12_mod;
    HMODULE dxgi_mod;
    FARPROC p_dev;
    FARPROC p_dxgi;
    (void)once;
    (void)parameter;
    (void)context;

    d3d12_mod = LoadLibraryExW(L"d3d12.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!d3d12_mod) return FALSE;
    dxgi_mod = LoadLibraryExW(L"dxgi.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dxgi_mod) {
        FreeLibrary(d3d12_mod);
        return FALSE;
    }
    p_dev = GetProcAddress(d3d12_mod, "D3D12CreateDevice");
    p_dxgi = GetProcAddress(dxgi_mod, "CreateDXGIFactory1");
    if (!p_dev || !p_dxgi) {
        FreeLibrary(dxgi_mod);
        FreeLibrary(d3d12_mod);
        return FALSE;
    }
    memcpy(&rt_d3d12_create_device_fn, &p_dev, sizeof(p_dev));
    memcpy(&rt_d3d12_create_dxgi_factory_fn, &p_dxgi, sizeof(p_dxgi));
    return TRUE;
}

static int rt_d3d12_is_warp_or_software(const DXGI_ADAPTER_DESC1 *desc) {
    if (!desc) return 1;
    if (desc->Flags & DXGI_ADAPTER_FLAG_SOFTWARE) return 1;
    if (desc->VendorId == 0x1414u && (desc->DeviceId == 0x008Cu || desc->DeviceId == 0x008Du)) return 1;
    return 0;
}

static uint64_t rt_d3d12_hash_u32(uint64_t hash, uint32_t value) {
    hash ^= value;
    return hash * UINT64_C(1099511628211);
}

static int64_t rt_d3d12_adapter_identity(const DXGI_ADAPTER_DESC1 *desc) {
    uint64_t hash = UINT64_C(1469598103934665603);
    if (!desc || rt_d3d12_is_warp_or_software(desc)) return 0;
    hash = rt_d3d12_hash_u32(hash, desc->VendorId);
    hash = rt_d3d12_hash_u32(hash, desc->DeviceId);
    hash = rt_d3d12_hash_u32(hash, desc->SubSysId);
    hash = rt_d3d12_hash_u32(hash, desc->Revision);
    hash = rt_d3d12_hash_u32(hash, desc->AdapterLuid.LowPart);
    hash = rt_d3d12_hash_u32(hash, (uint32_t)desc->AdapterLuid.HighPart);
    hash &= ((uint64_t)INT64_MAX >> 3);
    if (hash == 0) hash = 1;
    return (int64_t)hash;
}

static void rt_d3d12_close_device(RtD3d12Device *state) {
    if (state->queue_event) CloseHandle(state->queue_event);
    if (state->queue_fence) ID3D12Fence_Release(state->queue_fence);
    if (state->cmd_list) ID3D12GraphicsCommandList_Release(state->cmd_list);
    if (state->allocator) ID3D12CommandAllocator_Release(state->allocator);
    if (state->queue) ID3D12CommandQueue_Release(state->queue);
    if (state->device) ID3D12Device_Release(state->device);
    memset(state, 0, sizeof(*state));
}

static int rt_d3d12_open_device(RtD3d12Device *state) {
    IDXGIFactory1 *factory = NULL;
    IDXGIAdapter1 *hw_adapter = NULL;
    DXGI_ADAPTER_DESC1 hw_desc;
    UINT raw_idx = 0;
    D3D12_COMMAND_QUEUE_DESC qdesc;
    HRESULT hr;

    memset(state, 0, sizeof(*state));
    memset(&hw_desc, 0, sizeof(hw_desc));
    if (!InitOnceExecuteOnce(&rt_d3d12_driver_once, rt_d3d12_load_driver, NULL, NULL)) return 0;

    hr = rt_d3d12_create_dxgi_factory_fn(&IID_IDXGIFactory1, (void **)&factory);
    if (FAILED(hr) || !factory) return 0;

    for (raw_idx = 0; ; raw_idx++) {
        IDXGIAdapter1 *adapter = NULL;
        DXGI_ADAPTER_DESC1 desc;
        ID3D12Device *probe = NULL;
        hr = IDXGIFactory1_EnumAdapters1(factory, raw_idx, &adapter);
        if (hr == DXGI_ERROR_NOT_FOUND) break;
        if (FAILED(hr) || !adapter) continue;
        memset(&desc, 0, sizeof(desc));
        if (SUCCEEDED(IDXGIAdapter1_GetDesc1(adapter, &desc)) && !rt_d3d12_is_warp_or_software(&desc)) {
            if (SUCCEEDED(rt_d3d12_create_device_fn((IUnknown *)adapter, D3D_FEATURE_LEVEL_11_0,
                                                    &IID_ID3D12Device, (void **)&probe)) && probe) {
                hw_adapter = adapter;
                hw_desc = desc;
                state->device = probe;
                break;
            }
        }
        IDXGIAdapter1_Release(adapter);
    }
    IDXGIFactory1_Release(factory);
    if (!hw_adapter || !state->device) return 0;
    IDXGIAdapter1_Release(hw_adapter);

    state->identity = rt_d3d12_adapter_identity(&hw_desc);
    if (state->identity <= 0) goto fail;

    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Type = D3D12_COMMAND_LIST_TYPE_DIRECT;
    qdesc.Priority = D3D12_COMMAND_QUEUE_PRIORITY_NORMAL;
    qdesc.Flags = D3D12_COMMAND_QUEUE_FLAG_NONE;
    hr = ID3D12Device_CreateCommandQueue(state->device, &qdesc, &IID_ID3D12CommandQueue,
                                         (void **)&state->queue);
    if (FAILED(hr) || !state->queue) goto fail;

    hr = ID3D12Device_CreateCommandAllocator(state->device, D3D12_COMMAND_LIST_TYPE_DIRECT,
                                             &IID_ID3D12CommandAllocator, (void **)&state->allocator);
    if (FAILED(hr) || !state->allocator) goto fail;

    hr = ID3D12Device_CreateCommandList(state->device, 0, D3D12_COMMAND_LIST_TYPE_DIRECT,
                                        state->allocator, NULL, &IID_ID3D12GraphicsCommandList,
                                        (void **)&state->cmd_list);
    if (FAILED(hr) || !state->cmd_list) goto fail;
    ID3D12GraphicsCommandList_Close(state->cmd_list);

    hr = ID3D12Device_CreateFence(state->device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&state->queue_fence);
    if (FAILED(hr) || !state->queue_fence) goto fail;

    state->queue_event = CreateEventA(NULL, FALSE, FALSE, NULL);
    if (!state->queue_event) goto fail;
    state->next_fence_value = 1;
    return 1;

fail:
    rt_d3d12_close_device(state);
    return 0;
}

static int rt_d3d12_wait_fence_val(ID3D12Fence *fence, HANDLE ev, uint64_t val, DWORD timeout_ms) {
    HRESULT hr;
    DWORD w;
    if (!fence || !ev) return -1;
    if (ID3D12Fence_GetCompletedValue(fence) >= val) return 1;
    hr = ID3D12Fence_SetEventOnCompletion(fence, val, ev);
    if (FAILED(hr)) return -1;
    w = WaitForSingleObject(ev, timeout_ms);
    if (w == WAIT_OBJECT_0) return (ID3D12Fence_GetCompletedValue(fence) >= val) ? 1 : -1;
    if (w == WAIT_TIMEOUT) return 0;
    return -1;
}

int64_t rt_d3d12_hardware_adapter_identity(void) {
    RtD3d12Device dev;
    int64_t id;
    if (!rt_d3d12_open_device(&dev)) return 0;
    id = dev.identity;
    rt_d3d12_close_device(&dev);
    return id;
}

static RtD3d12Fence *rt_d3d12_fence_find_locked(int64_t id) {
    RtD3d12Fence *cur = rt_d3d12_fences;
    while (cur) {
        if (cur->id == id) return cur;
        cur = cur->next;
    }
    return NULL;
}

static void rt_d3d12_fence_unlink_and_free_locked(RtD3d12Fence *f) {
    RtD3d12Fence **link = &rt_d3d12_fences;
    while (*link && *link != f) link = &(*link)->next;
    if (*link == f) *link = f->next;
    if (f->fence) ID3D12Fence_Release(f->fence);
    rt_d3d12_close_device(&f->device);
    free(f);
}

int64_t rt_d3d12_create_fence(void) {
    RtD3d12Fence *f = NULL;
    HRESULT hr;
    int64_t id;

    if (!rt_d3d12_enter()) return 0;
    f = (RtD3d12Fence *)calloc(1, sizeof(RtD3d12Fence));
    if (!f) goto fail;
    if (!rt_d3d12_open_device(&f->device)) goto fail;

    f->target_value = 1;
    hr = ID3D12Device_CreateFence(f->device.device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&f->fence);
    if (FAILED(hr) || !f->fence) goto fail;

    hr = ID3D12CommandQueue_Signal(f->device.queue, f->fence, f->target_value);
    if (FAILED(hr)) goto fail;

    id = rt_d3d12_next_fence_id++;
    f->id = id;
    f->next = rt_d3d12_fences;
    rt_d3d12_fences = f;
    rt_d3d12_leave();
    return id;

fail:
    if (f) {
        if (f->fence) ID3D12Fence_Release(f->fence);
        rt_d3d12_close_device(&f->device);
        free(f);
    }
    rt_d3d12_leave();
    return 0;
}

int64_t rt_d3d12_wait_fence(int64_t fence_id, int64_t timeout_ms) {
    RtD3d12Fence *f;
    ID3D12Fence *fence = NULL;
    HANDLE ev = NULL;
    uint64_t target = 0;
    DWORD wait_ms;
    int r;

    if (fence_id <= 0 || !rt_d3d12_enter()) return -1;
    f = rt_d3d12_fence_find_locked(fence_id);
    if (!f || !f->fence) {
        rt_d3d12_leave();
        return -1;
    }
    fence = f->fence;
    target = f->target_value;
    ID3D12Fence_AddRef(fence);
    rt_d3d12_leave();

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
    r = rt_d3d12_wait_fence_val(fence, ev, target, wait_ms);
    CloseHandle(ev);
    ID3D12Fence_Release(fence);
    return r;
}

int64_t rt_d3d12_destroy_fence(int64_t fence_id) {
    RtD3d12Fence *f;
    if (fence_id <= 0 || !rt_d3d12_enter()) return 0;
    f = rt_d3d12_fence_find_locked(fence_id);
    if (!f) {
        rt_d3d12_leave();
        return 0;
    }
    rt_d3d12_fence_unlink_and_free_locked(f);
    rt_d3d12_leave();
    return 1;
}

int64_t rt_d3d12_timestamp_queries_supported(void) {
    RtD3d12Device dev;
    UINT64 freq = 0;
    D3D12_QUERY_HEAP_DESC qhd;
    ID3D12QueryHeap *qh = NULL;
    HRESULT hr;
    int ok = 0;

    if (!rt_d3d12_open_device(&dev)) return 0;
    hr = ID3D12CommandQueue_GetTimestampFrequency(dev.queue, &freq);
    if (SUCCEEDED(hr) && freq > 0) {
        memset(&qhd, 0, sizeof(qhd));
        qhd.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP;
        qhd.Count = 2;
        hr = ID3D12Device_CreateQueryHeap(dev.device, &qhd, &IID_ID3D12QueryHeap, (void **)&qh);
        if (SUCCEEDED(hr) && qh) {
            ok = 1;
            ID3D12QueryHeap_Release(qh);
        }
    }
    rt_d3d12_close_device(&dev);
    return ok ? 1 : 0;
}

static RtD3d12TimestampQuery *rt_d3d12_ts_find_locked(int64_t id) {
    RtD3d12TimestampQuery *cur = rt_d3d12_ts_queries;
    while (cur) {
        if (cur->id == id) return cur;
        cur = cur->next;
    }
    return NULL;
}

static void rt_d3d12_ts_unlink_and_free_locked(RtD3d12TimestampQuery *ts) {
    RtD3d12TimestampQuery **link = &rt_d3d12_ts_queries;
    while (*link && *link != ts) link = &(*link)->next;
    if (*link == ts) *link = ts->next;
    if (ts->readback_buf) ID3D12Resource_Release(ts->readback_buf);
    if (ts->query_heap) ID3D12QueryHeap_Release(ts->query_heap);
    rt_d3d12_close_device(&ts->device);
    free(ts);
}

int64_t rt_d3d12_create_timestamp_query(void) {
    RtD3d12TimestampQuery *ts = NULL;
    D3D12_QUERY_HEAP_DESC qhd;
    D3D12_HEAP_PROPERTIES hp;
    D3D12_RESOURCE_DESC rdesc;
    HRESULT hr;
    int64_t id;

    if (!rt_d3d12_enter()) return 0;
    ts = (RtD3d12TimestampQuery *)calloc(1, sizeof(RtD3d12TimestampQuery));
    if (!ts) goto fail;
    if (!rt_d3d12_open_device(&ts->device)) goto fail;

    memset(&qhd, 0, sizeof(qhd));
    qhd.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP;
    qhd.Count = 2;
    hr = ID3D12Device_CreateQueryHeap(ts->device.device, &qhd, &IID_ID3D12QueryHeap,
                                      (void **)&ts->query_heap);
    if (FAILED(hr) || !ts->query_heap) goto fail;

    memset(&hp, 0, sizeof(hp));
    hp.Type = D3D12_HEAP_TYPE_READBACK;
    hp.CreationNodeMask = 1;
    hp.VisibleNodeMask = 1;
    memset(&rdesc, 0, sizeof(rdesc));
    rdesc.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER;
    rdesc.Width = 16u;
    rdesc.Height = 1;
    rdesc.DepthOrArraySize = 1;
    rdesc.MipLevels = 1;
    rdesc.Format = DXGI_FORMAT_UNKNOWN;
    rdesc.SampleDesc.Count = 1;
    rdesc.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    hr = ID3D12Device_CreateCommittedResource(ts->device.device, &hp, D3D12_HEAP_FLAG_NONE, &rdesc,
                                              D3D12_RESOURCE_STATE_COPY_DEST, NULL,
                                              &IID_ID3D12Resource, (void **)&ts->readback_buf);
    if (FAILED(hr) || !ts->readback_buf) goto fail;

    id = rt_d3d12_next_ts_id++;
    ts->id = id;
    ts->state = 0;
    ts->next = rt_d3d12_ts_queries;
    rt_d3d12_ts_queries = ts;
    rt_d3d12_leave();
    return id;

fail:
    if (ts) {
        if (ts->readback_buf) ID3D12Resource_Release(ts->readback_buf);
        if (ts->query_heap) ID3D12QueryHeap_Release(ts->query_heap);
        rt_d3d12_close_device(&ts->device);
        free(ts);
    }
    rt_d3d12_leave();
    return 0;
}

int64_t rt_d3d12_begin_timestamp_query(int64_t ts_id) {
    RtD3d12TimestampQuery *ts;
    ID3D12CommandList *lists[1];
    uint64_t fence_val;
    HRESULT hr;
    if (ts_id <= 0 || !rt_d3d12_enter()) return 0;
    ts = rt_d3d12_ts_find_locked(ts_id);
    if (!ts || !ts->device.allocator || !ts->device.cmd_list || !ts->device.queue || !ts->query_heap) {
        rt_d3d12_leave();
        return 0;
    }
    hr = ID3D12CommandAllocator_Reset(ts->device.allocator);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    hr = ID3D12GraphicsCommandList_Reset(ts->device.cmd_list, ts->device.allocator, NULL);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    ID3D12GraphicsCommandList_EndQuery(ts->device.cmd_list, ts->query_heap,
                                       D3D12_QUERY_TYPE_TIMESTAMP, 0);
    hr = ID3D12GraphicsCommandList_Close(ts->device.cmd_list);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    lists[0] = (ID3D12CommandList *)ts->device.cmd_list;
    ID3D12CommandQueue_ExecuteCommandLists(ts->device.queue, 1, lists);
    fence_val = ts->device.next_fence_value++;
    hr = ID3D12CommandQueue_Signal(ts->device.queue, ts->device.queue_fence, fence_val);
    if (FAILED(hr) || rt_d3d12_wait_fence_val(ts->device.queue_fence, ts->device.queue_event, fence_val, 5000u) != 1) {
        rt_d3d12_leave();
        return 0;
    }
    ts->state = 1;
    rt_d3d12_leave();
    return 1;
}

int64_t rt_d3d12_end_timestamp_query(int64_t ts_id) {
    RtD3d12TimestampQuery *ts;
    ID3D12CommandList *lists[1];
    uint64_t fence_val;
    HRESULT hr;

    if (ts_id <= 0 || !rt_d3d12_enter()) return 0;
    ts = rt_d3d12_ts_find_locked(ts_id);
    if (!ts || ts->state != 1 || !ts->device.allocator || !ts->device.cmd_list || !ts->device.queue || !ts->query_heap) {
        rt_d3d12_leave();
        return 0;
    }
    hr = ID3D12CommandAllocator_Reset(ts->device.allocator);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    hr = ID3D12GraphicsCommandList_Reset(ts->device.cmd_list, ts->device.allocator, NULL);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    ID3D12GraphicsCommandList_EndQuery(ts->device.cmd_list, ts->query_heap,
                                       D3D12_QUERY_TYPE_TIMESTAMP, 1);
    ID3D12GraphicsCommandList_ResolveQueryData(ts->device.cmd_list, ts->query_heap,
                                               D3D12_QUERY_TYPE_TIMESTAMP, 0, 2,
                                               ts->readback_buf, 0);
    hr = ID3D12GraphicsCommandList_Close(ts->device.cmd_list);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }

    lists[0] = (ID3D12CommandList *)ts->device.cmd_list;
    ID3D12CommandQueue_ExecuteCommandLists(ts->device.queue, 1, lists);
    fence_val = ts->device.next_fence_value++;
    hr = ID3D12CommandQueue_Signal(ts->device.queue, ts->device.queue_fence, fence_val);
    if (FAILED(hr)) { rt_d3d12_leave(); return 0; }
    if (rt_d3d12_wait_fence_val(ts->device.queue_fence, ts->device.queue_event, fence_val, 5000u) != 1) {
        rt_d3d12_leave();
        return 0;
    }
    ts->state = 2;
    rt_d3d12_leave();
    return 1;
}

int64_t rt_d3d12_resolve_timestamp_ns(int64_t ts_id, int64_t out_info_ptr) {
    RtD3d12TimestampQuery *ts;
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
    if (ts_id <= 0 || !rt_d3d12_enter()) return -1;
    ts = rt_d3d12_ts_find_locked(ts_id);
    if (!ts || ts->state != 2 || !ts->device.queue || !ts->readback_buf) {
        rt_d3d12_leave();
        return -1;
    }
    hr = ID3D12CommandQueue_GetTimestampFrequency(ts->device.queue, &freq);
    if (FAILED(hr) || freq == 0) {
        rt_d3d12_leave();
        return -1;
    }
    hr = ID3D12Resource_Map(ts->readback_buf, 0, &read_range, &mapped);
    if (FAILED(hr) || !mapped) {
        rt_d3d12_leave();
        return -1;
    }
    memcpy(ticks, mapped, sizeof(ticks));
    ID3D12Resource_Unmap(ts->readback_buf, 0, &write_range);
    rt_d3d12_leave();

    if (out_info) {
        out_info[0] = (int64_t)ticks[0];
        out_info[1] = (int64_t)ticks[1];
        out_info[2] = (int64_t)freq;
        out_info[3] = 0;
    }
    return rt_d3d12_scale_timestamp_ns((int64_t)ticks[0], (int64_t)ticks[1], (int64_t)freq, 0);
}

int64_t rt_d3d12_destroy_timestamp_query(int64_t ts_id) {
    RtD3d12TimestampQuery *ts;
    if (ts_id <= 0 || !rt_d3d12_enter()) return 0;
    ts = rt_d3d12_ts_find_locked(ts_id);
    if (!ts) {
        rt_d3d12_leave();
        return 0;
    }
    rt_d3d12_ts_unlink_and_free_locked(ts);
    rt_d3d12_leave();
    return 1;
}

static RtD3d12Submission *rt_d3d12_submission_find_locked(int64_t id) {
    RtD3d12Submission *cur = rt_d3d12_submissions;
    while (cur) {
        if (cur->id == id) return cur;
        cur = cur->next;
    }
    return NULL;
}

static int rt_d3d12_submission_was_retired_locked(int64_t id) {
    uint32_t i;
    for (i = 0; i < RT_D3D12_RETIRED_ID_CACHE; i++) {
        if (rt_d3d12_retired_ids[i] == id) return 1;
    }
    return 0;
}

static void rt_d3d12_submission_unlink_and_free_locked(RtD3d12Submission *sub) {
    RtD3d12Submission **link = &rt_d3d12_submissions;
    while (*link && *link != sub) link = &(*link)->next;
    if (*link == sub) *link = sub->next;
    if (sub->fence) ID3D12Fence_Release(sub->fence);
    rt_d3d12_close_device(&sub->device);
    free(sub);
}

int64_t rt_d3d12_submission_submit(void) {
    RtD3d12Submission *sub = NULL;
    HRESULT hr;
    int64_t id;

    if (!rt_d3d12_enter()) return 0;
    sub = (RtD3d12Submission *)calloc(1, sizeof(RtD3d12Submission));
    if (!sub) goto fail;
    if (!rt_d3d12_open_device(&sub->device)) goto fail;

    sub->target_value = 1;
    hr = ID3D12Device_CreateFence(sub->device.device, 0, D3D12_FENCE_FLAG_NONE,
                                  &IID_ID3D12Fence, (void **)&sub->fence);
    if (FAILED(hr) || !sub->fence) goto fail;

    hr = ID3D12CommandQueue_Signal(sub->device.queue, sub->fence, sub->target_value);
    if (FAILED(hr)) goto fail;

    id = rt_d3d12_next_submission_id++;
    sub->id = id;
    sub->phase = RT_D3D12_SUBMISSION_SUBMITTED;
    sub->next = rt_d3d12_submissions;
    rt_d3d12_submissions = sub;
    rt_d3d12_leave();
    return id;

fail:
    if (sub) {
        if (sub->fence) ID3D12Fence_Release(sub->fence);
        rt_d3d12_close_device(&sub->device);
        free(sub);
    }
    rt_d3d12_leave();
    return 0;
}

int64_t rt_d3d12_submission_poll(int64_t submission_id) {
    RtD3d12Submission *sub;
    int phase;
    if (submission_id <= 0 || !rt_d3d12_enter()) return -1;
    if (rt_d3d12_submission_was_retired_locked(submission_id)) {
        rt_d3d12_leave();
        return RT_D3D12_SUBMISSION_RETIRED;
    }
    sub = rt_d3d12_submission_find_locked(submission_id);
    if (!sub) {
        rt_d3d12_leave();
        return -1;
    }
    if (sub->phase == RT_D3D12_SUBMISSION_SUBMITTED && sub->fence) {
        if (ID3D12Fence_GetCompletedValue(sub->fence) >= sub->target_value) {
            sub->phase = RT_D3D12_SUBMISSION_GPU_FINISHED;
        }
    }
    phase = sub->phase;
    rt_d3d12_leave();
    return phase;
}

int64_t rt_d3d12_submission_complete(int64_t submission_id) {
    RtD3d12Submission *sub;
    int phase;
    if (submission_id <= 0 || !rt_d3d12_enter()) return -1;
    sub = rt_d3d12_submission_find_locked(submission_id);
    if (!sub || sub->phase != RT_D3D12_SUBMISSION_GPU_FINISHED) {
        rt_d3d12_leave();
        return -1;
    }
    sub->phase = RT_D3D12_SUBMISSION_COMPLETED;
    phase = sub->phase;
    rt_d3d12_leave();
    return phase;
}

int64_t rt_d3d12_submission_retire(int64_t submission_id) {
    RtD3d12Submission *sub;
    if (submission_id <= 0 || !rt_d3d12_enter()) return -1;
    if (rt_d3d12_submission_was_retired_locked(submission_id)) {
        rt_d3d12_leave();
        return RT_D3D12_SUBMISSION_RETIRED;
    }
    sub = rt_d3d12_submission_find_locked(submission_id);
    if (!sub || sub->phase != RT_D3D12_SUBMISSION_COMPLETED) {
        rt_d3d12_leave();
        return -1;
    }
    rt_d3d12_submission_unlink_and_free_locked(sub);
    rt_d3d12_retired_ids[rt_d3d12_retired_cursor++ % RT_D3D12_RETIRED_ID_CACHE] = submission_id;
    rt_d3d12_leave();
    return RT_D3D12_SUBMISSION_RETIRED;
}

int64_t rt_d3d12_submission_abandon(int64_t submission_id) {
    RtD3d12Submission *sub;
    if (submission_id <= 0 || !rt_d3d12_enter()) return 0;
    sub = rt_d3d12_submission_find_locked(submission_id);
    if (!sub) {
        rt_d3d12_leave();
        return 0;
    }
    rt_d3d12_submission_unlink_and_free_locked(sub);
    rt_d3d12_leave();
    return 1;
}

#else

int64_t rt_d3d12_hardware_adapter_identity(void) { return 0; }
int64_t rt_d3d12_create_fence(void) { return 0; }
int64_t rt_d3d12_wait_fence(int64_t fence_id, int64_t timeout_ms) {
    (void)fence_id; (void)timeout_ms;
    return -1;
}
int64_t rt_d3d12_destroy_fence(int64_t fence_id) {
    (void)fence_id;
    return 0;
}
int64_t rt_d3d12_timestamp_queries_supported(void) { return 0; }
int64_t rt_d3d12_create_timestamp_query(void) { return 0; }
int64_t rt_d3d12_begin_timestamp_query(int64_t ts_id) {
    (void)ts_id;
    return 0;
}
int64_t rt_d3d12_end_timestamp_query(int64_t ts_id) {
    (void)ts_id;
    return 0;
}
int64_t rt_d3d12_resolve_timestamp_ns(int64_t ts_id, int64_t out_info_ptr) {
    (void)ts_id; (void)out_info_ptr;
    return -1;
}
int64_t rt_d3d12_destroy_timestamp_query(int64_t ts_id) {
    (void)ts_id;
    return 0;
}
int64_t rt_d3d12_submission_submit(void) { return 0; }
int64_t rt_d3d12_submission_poll(int64_t submission_id) {
    (void)submission_id;
    return -1;
}
int64_t rt_d3d12_submission_complete(int64_t submission_id) {
    (void)submission_id;
    return -1;
}
int64_t rt_d3d12_submission_retire(int64_t submission_id) {
    (void)submission_id;
    return -1;
}
int64_t rt_d3d12_submission_abandon(int64_t submission_id) {
    (void)submission_id;
    return 0;
}

#endif
