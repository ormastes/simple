#define SIMPLE_DIRECTX_LEXICAL_BUILDING_DLL 1
#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include "lexical_directx_provider_v1.h"

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t g_dx_lex_force_unavail = 0;
static int64_t g_dx_lex_device_index = -1;
static char g_dx_lex_last_err[512] = "";

#ifdef _WIN32

#define COBJMACROS
#define CINTERFACE
#define WIN32_LEAN_AND_MEAN
#define INITGUID

#include <windows.h>
#include <initguid.h>
#include <d3d11_1.h>
#include <dxgi1_2.h>
#include <d3dcompiler.h>

typedef HRESULT(WINAPI *PFN_CREATE_DXGI_FACTORY1_LEX)(REFIID riid, void **ppFactory);

static const char g_lexical_hlsl[] =
    "StructuredBuffer<uint> src_words : register(t0);\n"
    "StructuredBuffer<uint> file_starts : register(t1);\n"
    "StructuredBuffer<uint> file_lengths : register(t2);\n"
    "StructuredBuffer<uint> file_block_prefix : register(t3);\n"
    "RWStructuredBuffer<uint> out_blocks : register(u0);\n"
    "cbuffer LexicalCB : register(b0) {\n"
    "    uint file_count;\n"
    "    uint total_blocks;\n"
    "    uint _pad0;\n"
    "    uint _pad1;\n"
    "};\n"
    "[numthreads(64, 1, 1)]\n"
    "void cs_lexical_scan(uint3 gid : SV_DispatchThreadID) {\n"
    "    uint block_id = gid.x;\n"
    "    if (block_id >= total_blocks || file_count == 0u) return;\n"
    "    uint lo = 0u;\n"
    "    uint hi = file_count;\n"
    "    while (lo + 1u < hi) {\n"
    "        uint mid = lo + ((hi - lo) >> 1u);\n"
    "        if (file_block_prefix[mid] <= block_id) lo = mid;\n"
    "        else hi = mid;\n"
    "    }\n"
    "    uint file_idx = lo;\n"
    "    uint local_block = block_id - file_block_prefix[file_idx];\n"
    "    uint rel_offset = local_block << 5u;\n"
    "    uint flen = file_lengths[file_idx];\n"
    "    uint global_byte_base = file_starts[file_idx] + rel_offset;\n"
    "    uint rem = (rel_offset < flen) ? (flen - rel_offset) : 0u;\n"
    "    uint valid_bytes = (rem >= 32u) ? 32u : rem;\n"
    "    uint m_sq = 0u, m_dq = 0u, m_bs = 0u, m_h = 0u, m_nl = 0u;\n"
    "    uint m_sl = 0u, m_st = 0u, m_br = 0u, m_str = 0u, str_cnt = 0u;\n"
    "    for (uint i = 0u; i < valid_bytes; i++) {\n"
    "        uint byte_idx = global_byte_base + i;\n"
    "        uint word = src_words[byte_idx >> 2u];\n"
    "        uint b = (word >> ((byte_idx & 3u) << 3u)) & 0xFFu;\n"
    "        uint bit = 1u << i;\n"
    "        if (b == 0x27u) { m_sq |= bit; }\n"
    "        else if (b == 0x22u) { m_dq |= bit; }\n"
    "        else if (b == 0x5Cu) { m_bs |= bit; }\n"
    "        else if (b == 0x23u) { m_h  |= bit; }\n"
    "        else if (b == 0x0Au) { m_nl |= bit; }\n"
    "        else if (b == 0x2Fu) { m_sl |= bit; }\n"
    "        else if (b == 0x2Au) { m_st |= bit; }\n"
    "        else if (b == 123u || b == 125u) { m_br |= bit; m_str |= bit; str_cnt += 1u; }\n"
    "        else if (b == 40u || b == 41u || b == 91u || b == 93u || b == 44u || b == 58u) { m_str |= bit; str_cnt += 1u; }\n"
    "    }\n"
    "    uint base = block_id * 12u;\n"
    "    out_blocks[base + 0u]  = valid_bytes;\n"
    "    out_blocks[base + 1u]  = m_sq;\n"
    "    out_blocks[base + 2u]  = m_dq;\n"
    "    out_blocks[base + 3u]  = m_bs;\n"
    "    out_blocks[base + 4u]  = m_h;\n"
    "    out_blocks[base + 5u]  = m_nl;\n"
    "    out_blocks[base + 6u]  = m_sl;\n"
    "    out_blocks[base + 7u]  = m_st;\n"
    "    out_blocks[base + 8u]  = m_br;\n"
    "    out_blocks[base + 9u]  = m_str;\n"
    "    out_blocks[base + 10u] = str_cnt;\n"
    "    out_blocks[base + 11u] = file_idx;\n"
    "}\n";

static INIT_ONCE g_dx_lex_lock_once = INIT_ONCE_STATIC_INIT;
static CRITICAL_SECTION g_dx_lex_lock;

static BOOL CALLBACK dx_lex_init_lock_cb(PINIT_ONCE once, PVOID p, PVOID *ctx) {
    (void)once; (void)p; (void)ctx;
    InitializeCriticalSection(&g_dx_lex_lock);
    return TRUE;
}

static int dx_lex_enter(void) {
    if (!InitOnceExecuteOnce(&g_dx_lex_lock_once, dx_lex_init_lock_cb, NULL, NULL)) return 0;
    EnterCriticalSection(&g_dx_lex_lock);
    return 1;
}

static void dx_lex_leave(void) {
    LeaveCriticalSection(&g_dx_lex_lock);
}

typedef struct DxLexContext {
    int ready;
    ID3D11Device *device;
    ID3D11DeviceContext *context;
    ID3D11ComputeShader *cs;
    ID3D11Buffer *cb0;
    D3D_FEATURE_LEVEL fl;
    uint32_t vendor_id;
    uint32_t device_id;
    char device_name[128];
} DxLexContext;

static DxLexContext g_ctx;
static PFN_D3D11_CREATE_DEVICE g_lex_D3D11CreateDevice = NULL;
static PFN_CREATE_DXGI_FACTORY1_LEX g_lex_CreateDXGIFactory1 = NULL;
static pD3DCompile g_lex_D3DCompile = NULL;
static int g_lex_mods_loaded = 0;

static void dx_lex_set_err(const char *msg) {
    snprintf(g_dx_lex_last_err, sizeof(g_dx_lex_last_err), "%s", msg ? msg : "");
}

static uint64_t dx_lex_now_us(void) {
    LARGE_INTEGER f, c;
    if (!QueryPerformanceFrequency(&f) || f.QuadPart <= 0) return 0;
    QueryPerformanceCounter(&c);
    return (uint64_t)((c.QuadPart * 1000000LL) / f.QuadPart);
}

static int dx_lex_load_dlls(void) {
    HMODULE m_d3d11, m_dxgi, m_comp;
    FARPROC p_d3d11, p_dxgi, p_comp;
    if (g_lex_mods_loaded) return 1;
    m_d3d11 = LoadLibraryExW(L"d3d11.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    m_dxgi = LoadLibraryExW(L"dxgi.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    m_comp = LoadLibraryExW(L"d3dcompiler_47.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!m_d3d11 || !m_dxgi || !m_comp) {
        dx_lex_set_err("failed to load d3d11.dll/dxgi.dll/d3dcompiler_47.dll");
        return 0;
    }
    p_d3d11 = GetProcAddress(m_d3d11, "D3D11CreateDevice");
    p_dxgi = GetProcAddress(m_dxgi, "CreateDXGIFactory1");
    p_comp = GetProcAddress(m_comp, "D3DCompile");
    if (!p_d3d11 || !p_dxgi || !p_comp) {
        dx_lex_set_err("missing entrypoint in system D3D11/DXGI/D3DCompiler DLL");
        return 0;
    }
    memcpy(&g_lex_D3D11CreateDevice, &p_d3d11, sizeof(p_d3d11));
    memcpy(&g_lex_CreateDXGIFactory1, &p_dxgi, sizeof(p_dxgi));
    memcpy(&g_lex_D3DCompile, &p_comp, sizeof(p_comp));
    g_lex_mods_loaded = 1;
    return 1;
}

static int dx_lex_ensure_ready(int64_t *out_warm) {
    IDXGIFactory1 *factory = NULL;
    IDXGIAdapter1 *chosen = NULL;
    UINT idx = 0;
    int64_t target_hw = (g_dx_lex_device_index >= 0) ? g_dx_lex_device_index : 0;
    int64_t hw_idx = 0;
    static const D3D_FEATURE_LEVEL levels[] = { D3D_FEATURE_LEVEL_11_1, D3D_FEATURE_LEVEL_11_0 };
    ID3DBlob *code = NULL;
    ID3DBlob *errs = NULL;
    D3D11_BUFFER_DESC cbd;
    HRESULT hr;

    if (out_warm) *out_warm = g_ctx.ready ? 1 : 0;
    if (g_dx_lex_force_unavail) {
        dx_lex_set_err("forced unavailable");
        return 0;
    }
    if (g_ctx.ready) return 1;
    if (!dx_lex_load_dlls()) return 0;

    hr = g_lex_CreateDXGIFactory1(&IID_IDXGIFactory1, (void **)&factory);
    if (FAILED(hr) || !factory) { dx_lex_set_err("CreateDXGIFactory1 failed"); return 0; }
    for (;;) {
        IDXGIAdapter1 *ad = NULL;
        DXGI_ADAPTER_DESC1 desc1;
        hr = IDXGIFactory1_EnumAdapters1(factory, idx++, &ad);
        if (hr == DXGI_ERROR_NOT_FOUND || FAILED(hr) || !ad) break;
        memset(&desc1, 0, sizeof(desc1));
        if (SUCCEEDED(IDXGIAdapter1_GetDesc1(ad, &desc1)) &&
            !(desc1.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) &&
            !(desc1.VendorId == 0x1414u && (desc1.DeviceId == 0x008cu || desc1.DeviceId == 0x008du))) {
            if (hw_idx == target_hw && !chosen) {
                chosen = ad;
                WideCharToMultiByte(CP_UTF8, 0, desc1.Description, -1, g_ctx.device_name, sizeof(g_ctx.device_name), NULL, NULL);
                g_ctx.device_name[sizeof(g_ctx.device_name) - 1] = '\0';
                g_ctx.vendor_id = desc1.VendorId;
                g_ctx.device_id = desc1.DeviceId;
                hw_idx++;
                continue;
            }
            hw_idx++;
        }
        IDXGIAdapter1_Release(ad);
    }
    IDXGIFactory1_Release(factory);
    if (!chosen) { dx_lex_set_err("no non-WARP DirectX adapter found"); return 0; }

    hr = g_lex_D3D11CreateDevice((IDXGIAdapter *)chosen, D3D_DRIVER_TYPE_UNKNOWN, NULL,
                                 0u, levels, 2, D3D11_SDK_VERSION,
                                 &g_ctx.device, &g_ctx.fl, &g_ctx.context);
    if (hr == E_INVALIDARG) {
        hr = g_lex_D3D11CreateDevice((IDXGIAdapter *)chosen, D3D_DRIVER_TYPE_UNKNOWN, NULL,
                                     0u, &levels[1], 1, D3D11_SDK_VERSION,
                                     &g_ctx.device, &g_ctx.fl, &g_ctx.context);
    }
    IDXGIAdapter1_Release(chosen);
    if (FAILED(hr) || !g_ctx.device || !g_ctx.context) {
        dx_lex_set_err("D3D11CreateDevice failed");
        goto fail;
    }

    hr = g_lex_D3DCompile(g_lexical_hlsl, sizeof(g_lexical_hlsl) - 1, "lexical_directx.hlsl",
                          NULL, NULL, "cs_lexical_scan", "cs_5_0",
                          D3DCOMPILE_OPTIMIZATION_LEVEL3, 0, &code, &errs);
    if (FAILED(hr) || !code) {
        dx_lex_set_err(errs ? (const char *)ID3D10Blob_GetBufferPointer(errs) : "D3DCompile failed");
        if (errs) ID3D10Blob_Release(errs);
        if (code) ID3D10Blob_Release(code);
        goto fail;
    }
    if (errs) ID3D10Blob_Release(errs);
    hr = ID3D11Device_CreateComputeShader(g_ctx.device,
                                          ID3D10Blob_GetBufferPointer(code),
                                          ID3D10Blob_GetBufferSize(code),
                                          NULL, &g_ctx.cs);
    ID3D10Blob_Release(code);
    if (FAILED(hr) || !g_ctx.cs) { dx_lex_set_err("CreateComputeShader failed"); goto fail; }

    memset(&cbd, 0, sizeof(cbd));
    cbd.ByteWidth = 16;
    cbd.Usage = D3D11_USAGE_DYNAMIC;
    cbd.BindFlags = D3D11_BIND_CONSTANT_BUFFER;
    cbd.CPUAccessFlags = D3D11_CPU_ACCESS_WRITE;
    hr = ID3D11Device_CreateBuffer(g_ctx.device, &cbd, NULL, &g_ctx.cb0);
    if (FAILED(hr) || !g_ctx.cb0) { dx_lex_set_err("CreateBuffer(cb0) failed"); goto fail; }

    g_ctx.ready = 1;
    dx_lex_set_err("");
    return 1;

fail:
    if (g_ctx.cb0) { ID3D11Buffer_Release(g_ctx.cb0); g_ctx.cb0 = NULL; }
    if (g_ctx.cs) { ID3D11ComputeShader_Release(g_ctx.cs); g_ctx.cs = NULL; }
    if (g_ctx.context) { ID3D11DeviceContext_Release(g_ctx.context); g_ctx.context = NULL; }
    if (g_ctx.device) { ID3D11Device_Release(g_ctx.device); g_ctx.device = NULL; }
    g_ctx.ready = 0;
    return 0;
}

static int dx_lex_create_srv_buf(const void *data, uint32_t byte_len,
                                 ID3D11Buffer **out_buf, ID3D11ShaderResourceView **out_srv) {
    D3D11_BUFFER_DESC bdesc;
    D3D11_SUBRESOURCE_DATA init;
    D3D11_SHADER_RESOURCE_VIEW_DESC sdesc;
    HRESULT hr;
    uint32_t aligned = (byte_len < 4u) ? 4u : ((byte_len + 3u) & ~3u);
    void *padded = NULL;

    *out_buf = NULL;
    *out_srv = NULL;
    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.ByteWidth = aligned;
    bdesc.Usage = D3D11_USAGE_DEFAULT;
    bdesc.BindFlags = D3D11_BIND_SHADER_RESOURCE;
    bdesc.MiscFlags = D3D11_RESOURCE_MISC_BUFFER_STRUCTURED;
    bdesc.StructureByteStride = 4;

    if (data && byte_len > 0 && byte_len < aligned) {
        padded = calloc(1, aligned);
        if (!padded) return 0;
        memcpy(padded, data, byte_len);
    }
    memset(&init, 0, sizeof(init));
    init.pSysMem = padded ? padded : data;
    hr = ID3D11Device_CreateBuffer(g_ctx.device, &bdesc, (init.pSysMem != NULL) ? &init : NULL, out_buf);
    if (padded) free(padded);
    if (FAILED(hr) || !*out_buf) return 0;

    memset(&sdesc, 0, sizeof(sdesc));
    sdesc.Format = DXGI_FORMAT_UNKNOWN;
    sdesc.ViewDimension = D3D11_SRV_DIMENSION_BUFFER;
    sdesc.Buffer.NumElements = aligned / 4u;
    hr = ID3D11Device_CreateShaderResourceView(g_ctx.device, (ID3D11Resource *)*out_buf, &sdesc, out_srv);
    if (FAILED(hr) || !*out_srv) {
        ID3D11Buffer_Release(*out_buf);
        *out_buf = NULL;
        return 0;
    }
    return 1;
}

int64_t simple_directx_lexical_init(void) {
    int ok;
    if (!dx_lex_enter()) return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
    ok = dx_lex_ensure_ready(NULL);
    dx_lex_leave();
    return ok ? SIMPLE_DIRECTX_LEXICAL_STATUS_OK : SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
}

int64_t simple_directx_lexical_shutdown(void) {
    if (!dx_lex_enter()) return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
    if (g_ctx.cb0) { ID3D11Buffer_Release(g_ctx.cb0); g_ctx.cb0 = NULL; }
    if (g_ctx.cs) { ID3D11ComputeShader_Release(g_ctx.cs); g_ctx.cs = NULL; }
    if (g_ctx.context) { ID3D11DeviceContext_Release(g_ctx.context); g_ctx.context = NULL; }
    if (g_ctx.device) { ID3D11Device_Release(g_ctx.device); g_ctx.device = NULL; }
    g_ctx.ready = 0;
    dx_lex_leave();
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}

int64_t simple_directx_lexical_is_available(void) {
    int ok;
    if (!dx_lex_enter()) return 0;
    ok = dx_lex_ensure_ready(NULL);
    dx_lex_leave();
    return ok ? 1 : 0;
}

int64_t simple_directx_lexical_set_force_unavailable(int64_t force) {
    g_dx_lex_force_unavail = force ? 1 : 0;
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}

int64_t simple_directx_lexical_set_device_index(int64_t device_index) {
    if (!dx_lex_enter()) return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
    if (g_dx_lex_device_index != device_index) {
        g_dx_lex_device_index = device_index;
        if (g_ctx.ready) {
            if (g_ctx.cb0) { ID3D11Buffer_Release(g_ctx.cb0); g_ctx.cb0 = NULL; }
            if (g_ctx.cs) { ID3D11ComputeShader_Release(g_ctx.cs); g_ctx.cs = NULL; }
            if (g_ctx.context) { ID3D11DeviceContext_Release(g_ctx.context); g_ctx.context = NULL; }
            if (g_ctx.device) { ID3D11Device_Release(g_ctx.device); g_ctx.device = NULL; }
            g_ctx.ready = 0;
        }
    }
    dx_lex_leave();
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}

int64_t simple_directx_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len) {
    size_t len, cp;
    if (!out_buf || cap <= 0) return SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
    if (!dx_lex_enter()) return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
    if (!dx_lex_ensure_ready(NULL)) {
        dx_lex_leave();
        return SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
    }
    len = strlen(g_ctx.device_name);
    cp = (len < (size_t)(cap - 1)) ? len : (size_t)(cap - 1);
    if (cp > 0) memcpy(out_buf, g_ctx.device_name, cp);
    out_buf[cp] = '\0';
    if (out_len) *out_len = (int64_t)cp;
    dx_lex_leave();
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}

const char *simple_directx_lexical_last_error(void) {
    return g_dx_lex_last_err;
}

int64_t simple_directx_lexical_scan_batch(
    const uint8_t *source_bytes,
    uint64_t total_bytes,
    const uint32_t *file_starts,
    const uint32_t *file_lengths,
    uint32_t file_count,
    uint32_t *out_blocks,
    uint64_t out_blocks_cap_words,
    SimpleDirectXLexicalReceiptV1 *out_receipt
) {
    uint32_t *prefix = NULL;
    uint32_t total_blocks = 0;
    uint64_t t_start, t_h2d_end, t_kern_end, t_d2h_end;
    int64_t warm = 0;
    ID3D11Buffer *b_src = NULL, *b_st = NULL, *b_len = NULL, *b_pref = NULL, *b_out = NULL, *b_stg = NULL;
    ID3D11ShaderResourceView *s_src = NULL, *s_st = NULL, *s_len = NULL, *s_pref = NULL;
    ID3D11UnorderedAccessView *u_out = NULL;
    D3D11_BUFFER_DESC odesc, sdesc;
    D3D11_UNORDERED_ACCESS_VIEW_DESC udesc;
    D3D11_MAPPED_SUBRESOURCE mapped;
    uint32_t i;
    int64_t total_structural = 0;
    HRESULT hr;
    int rc = SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;

    if (out_receipt) memset(out_receipt, 0, sizeof(*out_receipt));
    if (!source_bytes || !file_starts || !file_lengths || file_count == 0 || !out_blocks ||
        total_bytes > UINT32_MAX || file_count > (UINT32_MAX / 4u)) {
        if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
        return SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
    }
    prefix = (uint32_t *)malloc((size_t)file_count * sizeof(uint32_t));
    if (!prefix) {
        if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
        return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED;
    }
    for (i = 0; i < file_count; i++) {
        uint64_t f_start = (uint64_t)file_starts[i];
        uint64_t f_len = (uint64_t)file_lengths[i];
        uint64_t b = (f_len + 31u) / 32u;
        uint64_t max_blocks = (uint64_t)(UINT32_MAX / (LEXICAL_DIRECTX_BLOCK_WORDS_V1 * 4u));
        if (f_start > total_bytes || f_len > total_bytes - f_start || b > max_blocks ||
            (uint64_t)total_blocks > max_blocks - b) {
            free(prefix);
            if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
            return SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
        }
        prefix[i] = total_blocks;
        total_blocks += (uint32_t)b;
    }
    if (((uint64_t)total_blocks + 63u) / 64u > 65535u) {
        free(prefix);
        if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
        return SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
    }
    if (out_blocks_cap_words < (uint64_t)total_blocks * LEXICAL_DIRECTX_BLOCK_WORDS_V1) {
        free(prefix);
        if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
        return SIMPLE_DIRECTX_LEXICAL_STATUS_INVALID;
    }

    if (!dx_lex_enter()) { free(prefix); return SIMPLE_DIRECTX_LEXICAL_STATUS_FAILED; }
    t_start = dx_lex_now_us();
    if (!dx_lex_ensure_ready(&warm)) {
        dx_lex_leave();
        free(prefix);
        if (out_receipt) out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
        return SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
    }

    if (total_blocks == 0) {
        rc = SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
        t_h2d_end = t_kern_end = t_d2h_end = dx_lex_now_us();
        goto report;
    }

    if (!dx_lex_create_srv_buf(source_bytes, (uint32_t)total_bytes, &b_src, &s_src) ||
        !dx_lex_create_srv_buf(file_starts, file_count * 4u, &b_st, &s_st) ||
        !dx_lex_create_srv_buf(file_lengths, file_count * 4u, &b_len, &s_len) ||
        !dx_lex_create_srv_buf(prefix, file_count * 4u, &b_pref, &s_pref)) {
        dx_lex_set_err("failed to create input SRV buffers");
        goto cleanup;
    }

    memset(&odesc, 0, sizeof(odesc));
    odesc.ByteWidth = total_blocks * LEXICAL_DIRECTX_BLOCK_WORDS_V1 * 4u;
    odesc.Usage = D3D11_USAGE_DEFAULT;
    odesc.BindFlags = D3D11_BIND_UNORDERED_ACCESS;
    odesc.MiscFlags = D3D11_RESOURCE_MISC_BUFFER_STRUCTURED;
    odesc.StructureByteStride = 4;
    hr = ID3D11Device_CreateBuffer(g_ctx.device, &odesc, NULL, &b_out);
    if (FAILED(hr) || !b_out) goto cleanup;

    memset(&udesc, 0, sizeof(udesc));
    udesc.Format = DXGI_FORMAT_UNKNOWN;
    udesc.ViewDimension = D3D11_UAV_DIMENSION_BUFFER;
    udesc.Buffer.NumElements = total_blocks * LEXICAL_DIRECTX_BLOCK_WORDS_V1;
    hr = ID3D11Device_CreateUnorderedAccessView(g_ctx.device, (ID3D11Resource *)b_out, &udesc, &u_out);
    if (FAILED(hr) || !u_out) goto cleanup;

    memset(&sdesc, 0, sizeof(sdesc));
    sdesc.ByteWidth = odesc.ByteWidth;
    sdesc.Usage = D3D11_USAGE_STAGING;
    sdesc.CPUAccessFlags = D3D11_CPU_ACCESS_READ;
    hr = ID3D11Device_CreateBuffer(g_ctx.device, &sdesc, NULL, &b_stg);
    if (FAILED(hr) || !b_stg) goto cleanup;

    {
        uint32_t cb[4] = { file_count, total_blocks, 0u, 0u };
        memset(&mapped, 0, sizeof(mapped));
        hr = ID3D11DeviceContext_Map(g_ctx.context, (ID3D11Resource *)g_ctx.cb0, 0, D3D11_MAP_WRITE_DISCARD, 0, &mapped);
        if (FAILED(hr) || !mapped.pData) {
            dx_lex_set_err("Map(cb0) failed");
            goto cleanup;
        }
        memcpy(mapped.pData, cb, sizeof(cb));
        ID3D11DeviceContext_Unmap(g_ctx.context, (ID3D11Resource *)g_ctx.cb0, 0);
    }
    t_h2d_end = dx_lex_now_us();

    {
        ID3D11ShaderResourceView *srvs[4] = { s_src, s_st, s_len, s_pref };
        ID3D11ShaderResourceView *null_srvs[4] = { NULL, NULL, NULL, NULL };
        ID3D11UnorderedAccessView *null_uav[1] = { NULL };
        UINT gx = (total_blocks + 63u) / 64u;
        ID3D11DeviceContext_CSSetShader(g_ctx.context, g_ctx.cs, NULL, 0);
        ID3D11DeviceContext_CSSetConstantBuffers(g_ctx.context, 0, 1, &g_ctx.cb0);
        ID3D11DeviceContext_CSSetShaderResources(g_ctx.context, 0, 4, srvs);
        ID3D11DeviceContext_CSSetUnorderedAccessViews(g_ctx.context, 0, 1, &u_out, NULL);
        ID3D11DeviceContext_Dispatch(g_ctx.context, gx, 1u, 1u);
        ID3D11DeviceContext_CSSetUnorderedAccessViews(g_ctx.context, 0, 1, null_uav, NULL);
        ID3D11DeviceContext_CSSetShaderResources(g_ctx.context, 0, 4, null_srvs);
    }

    ID3D11DeviceContext_CopyResource(g_ctx.context, (ID3D11Resource *)b_stg, (ID3D11Resource *)b_out);
    ID3D11DeviceContext_Flush(g_ctx.context);
    t_kern_end = dx_lex_now_us();

    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(g_ctx.context, (ID3D11Resource *)b_stg, 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) goto cleanup;
    memcpy(out_blocks, mapped.pData, odesc.ByteWidth);
    ID3D11DeviceContext_Unmap(g_ctx.context, (ID3D11Resource *)b_stg, 0);
    t_d2h_end = dx_lex_now_us();

    for (i = 0; i < total_blocks; i++) {
        total_structural += (int64_t)out_blocks[i * 12u + 10u];
    }
    rc = SIMPLE_DIRECTX_LEXICAL_STATUS_OK;

report:
    if (out_receipt) {
        out_receipt->status = rc;
        out_receipt->total_bytes = (int64_t)total_bytes;
        out_receipt->file_count = (int64_t)file_count;
        out_receipt->total_blocks = (int64_t)total_blocks;
        out_receipt->total_structural = total_structural;
        out_receipt->h2d_us = (int64_t)(t_h2d_end - t_start);
        out_receipt->kernel_us = (int64_t)(t_kern_end - t_h2d_end);
        out_receipt->d2h_us = (int64_t)(t_d2h_end - t_kern_end);
        out_receipt->sync_us = 0;
        out_receipt->total_us = (int64_t)(t_d2h_end - t_start);
        out_receipt->warm_reuse = warm;
        out_receipt->vendor_id = (int64_t)g_ctx.vendor_id;
        out_receipt->device_id = (int64_t)g_ctx.device_id;
        out_receipt->feature_level = (int64_t)g_ctx.fl;
        out_receipt->device_index = (g_dx_lex_device_index >= 0) ? g_dx_lex_device_index : 0;
        memcpy(out_receipt->device_name, g_ctx.device_name, sizeof(out_receipt->device_name));
    }

cleanup:
    if (rc != SIMPLE_DIRECTX_LEXICAL_STATUS_OK && out_receipt) {
        out_receipt->status = rc;
    }
    if (b_stg) ID3D11Buffer_Release(b_stg);
    if (u_out) ID3D11UnorderedAccessView_Release(u_out);
    if (b_out) ID3D11Buffer_Release(b_out);
    if (s_pref) ID3D11ShaderResourceView_Release(s_pref);
    if (b_pref) ID3D11Buffer_Release(b_pref);
    if (s_len) ID3D11ShaderResourceView_Release(s_len);
    if (b_len) ID3D11Buffer_Release(b_len);
    if (s_st) ID3D11ShaderResourceView_Release(s_st);
    if (b_st) ID3D11Buffer_Release(b_st);
    if (s_src) ID3D11ShaderResourceView_Release(s_src);
    if (b_src) ID3D11Buffer_Release(b_src);
    dx_lex_leave();
    free(prefix);
    return rc;
}

#else /* !_WIN32 */

int64_t simple_directx_lexical_init(void) {
    snprintf(g_dx_lex_last_err, sizeof(g_dx_lex_last_err), "DirectX lexical provider requires Windows");
    return SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
}

int64_t simple_directx_lexical_shutdown(void) { return SIMPLE_DIRECTX_LEXICAL_STATUS_OK; }
int64_t simple_directx_lexical_is_available(void) { return 0; }
int64_t simple_directx_lexical_set_force_unavailable(int64_t force) {
    g_dx_lex_force_unavail = force ? 1 : 0;
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}
int64_t simple_directx_lexical_set_device_index(int64_t device_index) {
    g_dx_lex_device_index = device_index;
    return SIMPLE_DIRECTX_LEXICAL_STATUS_OK;
}
int64_t simple_directx_lexical_device_name(char *out_buf, int64_t cap, int64_t *out_len) {
    (void)out_buf; (void)cap; (void)out_len;
    return SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
}
const char *simple_directx_lexical_last_error(void) { return g_dx_lex_last_err; }
int64_t simple_directx_lexical_scan_batch(
    const uint8_t *source_bytes, uint64_t total_bytes,
    const uint32_t *file_starts, const uint32_t *file_lengths, uint32_t file_count,
    uint32_t *out_blocks, uint64_t out_blocks_cap_words, SimpleDirectXLexicalReceiptV1 *out_receipt
) {
    (void)source_bytes; (void)total_bytes; (void)file_starts; (void)file_lengths;
    (void)file_count; (void)out_blocks; (void)out_blocks_cap_words;
    if (out_receipt) {
        memset(out_receipt, 0, sizeof(*out_receipt));
        out_receipt->status = SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
    }
    return SIMPLE_DIRECTX_LEXICAL_STATUS_UNAVAILABLE;
}

#endif /* _WIN32 */
