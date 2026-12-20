/*
 * spl_directx_linux_dxvk.c — Zero-SDK Direct3D-11-over-Vulkan (DXVK-Native) runtime
 * for Simple's DirectX SFFI loader (libspl_directx.so) on Linux.
 *
 * Self-contained C11: uses only <dlfcn.h>, <pthread.h>, <sched.h>, libc, and
 * "spl_directx.h" — zero external Windows SDK or DXVK header dependencies.
 * Dynamically resolves CreateDXGIFactory1 (libdxvk_dxgi.so) and
 * D3D11CreateDevice (libdxvk_d3d11.so) from build/dx/prefix/lib,
 * $SIMPLE_DXVK_LIBDIR, or standard dynamic library search paths.
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "spl_directx.h"

#include <dlfcn.h>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wchar.h>

/* --------------------------------------------------------------------------
 * Minimal Zero-SDK COM / DXGI / D3D11 ABI Definitions (matching dxvk-native)
 * -------------------------------------------------------------------------- */

typedef int32_t  DxHRESULT;
typedef uint32_t DxUINT;
typedef uint32_t DxULONG;
typedef int32_t  DxBOOL;
typedef size_t   DxSIZE_T;
typedef void    *DxHANDLE;

#define DX_S_OK                     ((DxHRESULT)0)
#define DX_S_FALSE                  ((DxHRESULT)1)
#define DX_E_INVALIDARG             ((DxHRESULT)0x80070057)
#define DX_DXGI_ERROR_NOT_FOUND     ((DxHRESULT)0x887A0002)
#define DX_SUCCEEDED(hr)            ((hr) >= 0)
#define DX_FAILED(hr)               ((hr) < 0)

#define DX_D3D_DRIVER_TYPE_UNKNOWN          0u
#define DX_D3D_FEATURE_LEVEL_11_0           0xb000u
#define DX_D3D_FEATURE_LEVEL_11_1           0xb100u
#define DX_D3D11_CREATE_DEVICE_BGRA_SUPPORT 0x20u
#define DX_D3D11_SDK_VERSION                7u

#define DX_DXGI_ADAPTER_FLAG_SOFTWARE       2u
#define DX_DXGI_FORMAT_UNKNOWN              0u
#define DX_DXGI_FORMAT_R32_TYPELESS         0x27u

#define DX_D3D11_USAGE_DEFAULT              0u
#define DX_D3D11_USAGE_STAGING              3u
#define DX_D3D11_BIND_SHADER_RESOURCE       0x8u
#define DX_D3D11_BIND_UNORDERED_ACCESS      0x80u
#define DX_D3D11_CPU_ACCESS_READ            0x20000u
#define DX_D3D11_RESOURCE_MISC_BUFFER_RAW   0x20u
#define DX_D3D11_RESOURCE_MISC_BUFFER_STRUCTURED 0x40u
#define DX_D3D11_MAP_READ                   1u

#define DX_D3D11_UAV_DIMENSION_BUFFER       1u
#define DX_D3D11_BUFFER_UAV_FLAG_RAW        0x1u
#define DX_D3D11_SRV_DIMENSION_BUFFER       1u
#define DX_D3D11_SRV_DIMENSION_BUFFEREX     11u
#define DX_D3D11_BUFFEREX_SRV_FLAG_RAW      0x1u
#define DX_D3D11_QUERY_EVENT                0u
#define DX_D3D11_QUERY_TIMESTAMP            2u
#define DX_D3D11_QUERY_TIMESTAMP_DISJOINT   3u
#define DX_D3D11_ASYNC_GETDATA_DONOTFLUSH   1u

typedef struct DxD3D11_QUERY_DATA_TIMESTAMP_DISJOINT {
    uint64_t Frequency;
    DxBOOL   Disjoint;
} DxD3D11_QUERY_DATA_TIMESTAMP_DISJOINT;

typedef struct DxGUID {
    uint32_t Data1;
    uint16_t Data2;
    uint16_t Data3;
    uint8_t  Data4[8];
} DxGUID;

typedef struct DxLUID {
    uint32_t LowPart;
    int32_t  HighPart;
} DxLUID;

typedef union DxLARGE_INTEGER {
    int64_t QuadPart;
} DxLARGE_INTEGER;

typedef struct DxDXGI_ADAPTER_DESC {
    wchar_t  Description[128];
    DxUINT   VendorId;
    DxUINT   DeviceId;
    DxUINT   SubSysId;
    DxUINT   Revision;
    DxSIZE_T DedicatedVideoMemory;
    DxSIZE_T DedicatedSystemMemory;
    DxSIZE_T SharedSystemMemory;
    DxLUID   AdapterLuid;
} DxDXGI_ADAPTER_DESC;

typedef struct DxDXGI_ADAPTER_DESC1 {
    wchar_t  Description[128];
    DxUINT   VendorId;
    DxUINT   DeviceId;
    DxUINT   SubSysId;
    DxUINT   Revision;
    DxSIZE_T DedicatedVideoMemory;
    DxSIZE_T DedicatedSystemMemory;
    DxSIZE_T SharedSystemMemory;
    DxLUID   AdapterLuid;
    DxUINT   Flags;
} DxDXGI_ADAPTER_DESC1;

typedef struct DxD3D11_BUFFER_DESC {
    DxUINT ByteWidth;
    DxUINT Usage;
    DxUINT BindFlags;
    DxUINT CPUAccessFlags;
    DxUINT MiscFlags;
    DxUINT StructureByteStride;
} DxD3D11_BUFFER_DESC;

typedef struct DxD3D11_SUBRESOURCE_DATA {
    const void *pSysMem;
    DxUINT      SysMemPitch;
    DxUINT      SysMemSlicePitch;
} DxD3D11_SUBRESOURCE_DATA;

typedef struct DxD3D11_MAPPED_SUBRESOURCE {
    void  *pData;
    DxUINT RowPitch;
    DxUINT DepthPitch;
} DxD3D11_MAPPED_SUBRESOURCE;

typedef struct DxD3D11_BOX {
    DxUINT left;
    DxUINT top;
    DxUINT front;
    DxUINT right;
    DxUINT bottom;
    DxUINT back;
} DxD3D11_BOX;

typedef struct DxD3D11_BUFFER_UAV {
    DxUINT FirstElement;
    DxUINT NumElements;
    DxUINT Flags;
} DxD3D11_BUFFER_UAV;

typedef struct DxD3D11_UNORDERED_ACCESS_VIEW_DESC {
    DxUINT Format;
    DxUINT ViewDimension;
    union {
        DxD3D11_BUFFER_UAV Buffer;
        DxUINT             Raw[6];
    } u;
} DxD3D11_UNORDERED_ACCESS_VIEW_DESC;

typedef struct DxD3D11_BUFFEREX_SRV {
    DxUINT FirstElement;
    DxUINT NumElements;
    DxUINT Flags;
} DxD3D11_BUFFEREX_SRV;

typedef struct DxD3D11_SHADER_RESOURCE_VIEW_DESC {
    DxUINT Format;
    DxUINT ViewDimension;
    union {
        DxD3D11_BUFFEREX_SRV BufferEx;
        DxUINT               Raw[6];
    } u;
} DxD3D11_SHADER_RESOURCE_VIEW_DESC;

typedef struct DxD3D11_QUERY_DESC {
    DxUINT Query;
    DxUINT MiscFlags;
} DxD3D11_QUERY_DESC;

typedef struct DxIUnknownVtbl DxIUnknownVtbl;
typedef struct DxIUnknown { const DxIUnknownVtbl *lpVtbl; } DxIUnknown;
struct DxIUnknownVtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
};

typedef struct DxIDXGIAdapterVtbl DxIDXGIAdapterVtbl;
typedef struct DxIDXGIAdapter { const DxIDXGIAdapterVtbl *lpVtbl; } DxIDXGIAdapter;
struct DxIDXGIAdapterVtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    DxHRESULT (*SetPrivateData)(void *self, const DxGUID *guid, DxUINT data_size, const void *data);
    DxHRESULT (*SetPrivateDataInterface)(void *self, const DxGUID *guid, const void *obj);
    DxHRESULT (*GetPrivateData)(void *self, const DxGUID *guid, DxUINT *data_size, void *data);
    DxHRESULT (*GetParent)(void *self, const DxGUID *riid, void **parent);
    DxHRESULT (*EnumOutputs)(void *self, DxUINT idx, void **output);
    DxHRESULT (*GetDesc)(void *self, DxDXGI_ADAPTER_DESC *desc);
    DxHRESULT (*CheckInterfaceSupport)(void *self, const DxGUID *guid, DxLARGE_INTEGER *umd);
};

typedef struct DxIDXGIAdapter1Vtbl DxIDXGIAdapter1Vtbl;
typedef struct DxIDXGIAdapter1 { const DxIDXGIAdapter1Vtbl *lpVtbl; } DxIDXGIAdapter1;
struct DxIDXGIAdapter1Vtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    DxHRESULT (*SetPrivateData)(void *self, const DxGUID *guid, DxUINT data_size, const void *data);
    DxHRESULT (*SetPrivateDataInterface)(void *self, const DxGUID *guid, const void *obj);
    DxHRESULT (*GetPrivateData)(void *self, const DxGUID *guid, DxUINT *data_size, void *data);
    DxHRESULT (*GetParent)(void *self, const DxGUID *riid, void **parent);
    DxHRESULT (*EnumOutputs)(void *self, DxUINT idx, void **output);
    DxHRESULT (*GetDesc)(void *self, DxDXGI_ADAPTER_DESC *desc);
    DxHRESULT (*CheckInterfaceSupport)(void *self, const DxGUID *guid, DxLARGE_INTEGER *umd);
    DxHRESULT (*GetDesc1)(void *self, DxDXGI_ADAPTER_DESC1 *desc);
};

typedef struct DxIDXGIDeviceVtbl DxIDXGIDeviceVtbl;
typedef struct DxIDXGIDevice { const DxIDXGIDeviceVtbl *lpVtbl; } DxIDXGIDevice;
struct DxIDXGIDeviceVtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    DxHRESULT (*SetPrivateData)(void *self, const DxGUID *guid, DxUINT data_size, const void *data);
    DxHRESULT (*SetPrivateDataInterface)(void *self, const DxGUID *guid, const void *obj);
    DxHRESULT (*GetPrivateData)(void *self, const DxGUID *guid, DxUINT *data_size, void *data);
    DxHRESULT (*GetParent)(void *self, const DxGUID *riid, void **parent);
    DxHRESULT (*GetAdapter)(void *self, DxIDXGIAdapter **adapter);
    DxHRESULT (*CreateSurface)(void *self, const void *desc, DxUINT cnt, DxUINT usage, const void *sr, void **surf);
    DxHRESULT (*QueryResourceResidency)(void *self, void *const *res, void *out, DxUINT cnt);
    DxHRESULT (*SetGPUThreadPriority)(void *self, int priority);
    DxHRESULT (*GetGPUThreadPriority)(void *self, int *priority);
};

typedef struct DxIDXGIFactory1Vtbl DxIDXGIFactory1Vtbl;
typedef struct DxIDXGIFactory1 { const DxIDXGIFactory1Vtbl *lpVtbl; } DxIDXGIFactory1;
struct DxIDXGIFactory1Vtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    DxHRESULT (*SetPrivateData)(void *self, const DxGUID *guid, DxUINT data_size, const void *data);
    DxHRESULT (*SetPrivateDataInterface)(void *self, const DxGUID *guid, const void *obj);
    DxHRESULT (*GetPrivateData)(void *self, const DxGUID *guid, DxUINT *data_size, void *data);
    DxHRESULT (*GetParent)(void *self, const DxGUID *riid, void **parent);
    DxHRESULT (*EnumAdapters)(void *self, DxUINT idx, DxIDXGIAdapter **adapter);
    DxHRESULT (*MakeWindowAssociation)(void *self, DxHANDLE window, DxUINT flags);
    DxHRESULT (*GetWindowAssociation)(void *self, DxHANDLE *window);
    DxHRESULT (*CreateSwapChain)(void *self, void *device, void *desc, void **sc);
    DxHRESULT (*CreateSoftwareAdapter)(void *self, void *swrast, DxIDXGIAdapter **adapter);
    DxHRESULT (*EnumAdapters1)(void *self, DxUINT idx, DxIDXGIAdapter1 **adapter);
    DxBOOL    (*IsCurrent)(void *self);
};

typedef struct DxID3D11DeviceVtbl DxID3D11DeviceVtbl;
typedef struct DxID3D11Device { const DxID3D11DeviceVtbl *lpVtbl; } DxID3D11Device;
struct DxID3D11DeviceVtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    DxHRESULT (*CreateBuffer)(void *self, const DxD3D11_BUFFER_DESC *pDesc, const DxD3D11_SUBRESOURCE_DATA *pInitialData, DxIUnknown **ppBuffer);
    DxHRESULT (*CreateTexture1D)(void *self, const void *pDesc, const void *pInit, void **ppTex);
    DxHRESULT (*CreateTexture2D)(void *self, const void *pDesc, const void *pInit, void **ppTex);
    DxHRESULT (*CreateTexture3D)(void *self, const void *pDesc, const void *pInit, void **ppTex);
    DxHRESULT (*CreateShaderResourceView)(void *self, void *pResource, const DxD3D11_SHADER_RESOURCE_VIEW_DESC *pDesc, DxIUnknown **ppSRView);
    DxHRESULT (*CreateUnorderedAccessView)(void *self, void *pResource, const DxD3D11_UNORDERED_ACCESS_VIEW_DESC *pDesc, DxIUnknown **ppUAView);
    DxHRESULT (*CreateRenderTargetView)(void *self, void *pResource, const void *pDesc, void **ppRTView);
    DxHRESULT (*CreateDepthStencilView)(void *self, void *pResource, const void *pDesc, void **ppDSView);
    DxHRESULT (*CreateInputLayout)(void *self, const void *ed, DxUINT n, const void *bc, DxSIZE_T blen, void **ppIL);
    DxHRESULT (*CreateVertexShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppVS);
    DxHRESULT (*CreateGeometryShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppGS);
    DxHRESULT (*CreateGeometryShaderWithStreamOutput)(void *self, const void *bc, DxSIZE_T blen, const void *so, DxUINT ne, const DxUINT *bs, DxUINT ns, DxUINT rs, void *cl, void **ppGS);
    DxHRESULT (*CreatePixelShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppPS);
    DxHRESULT (*CreateHullShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppHS);
    DxHRESULT (*CreateDomainShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppDS);
    DxHRESULT (*CreateComputeShader)(void *self, const void *bc, DxSIZE_T blen, void *cl, void **ppCS);
    DxHRESULT (*CreateClassLinkage)(void *self, void **ppLinkage);
    DxHRESULT (*CreateBlendState)(void *self, const void *desc, void **ppBS);
    DxHRESULT (*CreateDepthStencilState)(void *self, const void *desc, void **ppDSS);
    DxHRESULT (*CreateRasterizerState)(void *self, const void *desc, void **ppRS);
    DxHRESULT (*CreateSamplerState)(void *self, const void *desc, void **ppSS);
    DxHRESULT (*CreateQuery)(void *self, const DxD3D11_QUERY_DESC *pQueryDesc, DxIUnknown **ppQuery);
};

typedef struct DxID3D11DeviceContextVtbl DxID3D11DeviceContextVtbl;
typedef struct DxID3D11DeviceContext { const DxID3D11DeviceContextVtbl *lpVtbl; } DxID3D11DeviceContext;
struct DxID3D11DeviceContextVtbl {
    DxHRESULT (*QueryInterface)(void *self, const DxGUID *riid, void **ppv);
    DxULONG   (*AddRef)(void *self);
    DxULONG   (*Release)(void *self);
    void      (*GetDevice)(void *self, DxID3D11Device **ppDevice);
    DxHRESULT (*GetPrivateData)(void *self, const DxGUID *guid, DxUINT *sz, void *data);
    DxHRESULT (*SetPrivateData)(void *self, const DxGUID *guid, DxUINT sz, const void *data);
    DxHRESULT (*SetPrivateDataInterface)(void *self, const DxGUID *guid, const void *data);
    void      (*VSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*PSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*PSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*PSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*VSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*DrawIndexed)(void *self, DxUINT ic, DxUINT sil, int32_t bvl);
    void      (*Draw)(void *self, DxUINT vc, DxUINT svl);
    DxHRESULT (*Map)(void *self, void *pResource, DxUINT Subresource, DxUINT MapType, DxUINT MapFlags, DxD3D11_MAPPED_SUBRESOURCE *pMapped);
    void      (*Unmap)(void *self, void *pResource, DxUINT Subresource);
    void      (*PSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*IASetInputLayout)(void *self, void *il);
    void      (*IASetVertexBuffers)(void *self, DxUINT s, DxUINT n, void *const *b, const DxUINT *st, const DxUINT *of);
    void      (*IASetIndexBuffer)(void *self, void *b, DxUINT fmt, DxUINT off);
    void      (*DrawIndexedInstanced)(void *self, DxUINT ic, DxUINT inst, DxUINT sil, int32_t bvl, DxUINT si);
    void      (*DrawInstanced)(void *self, DxUINT vc, DxUINT inst, DxUINT svl, DxUINT si);
    void      (*GSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*GSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*IASetPrimitiveTopology)(void *self, DxUINT topo);
    void      (*VSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*VSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*Begin)(void *self, void *pAsync);
    void      (*End)(void *self, void *pAsync);
    DxHRESULT (*GetData)(void *self, void *pAsync, void *pData, DxUINT DataSize, DxUINT GetDataFlags);
    void      (*SetPredication)(void *self, void *p, DxBOOL v);
    void      (*GSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*GSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*OMSetRenderTargets)(void *self, DxUINT n, void *const *r, void *d);
    void      (*OMSetRenderTargetsAndUnorderedAccessViews)(void *self, DxUINT nr, void *const *r, void *d, DxUINT us, DxUINT nu, void *const *u, const DxUINT *ic);
    void      (*OMSetBlendState)(void *self, void *bs, const float bf[4], DxUINT sm);
    void      (*OMSetDepthStencilState)(void *self, void *ds, DxUINT sr);
    void      (*SOSetTargets)(void *self, DxUINT n, void *const *b, const DxUINT *o);
    void      (*DrawAuto)(void *self);
    void      (*DrawIndexedInstancedIndirect)(void *self, void *b, DxUINT off);
    void      (*DrawInstancedIndirect)(void *self, void *b, DxUINT off);
    void      (*Dispatch)(void *self, DxUINT x, DxUINT y, DxUINT z);
    void      (*DispatchIndirect)(void *self, void *b, DxUINT off);
    void      (*RSSetState)(void *self, void *rs);
    void      (*RSSetViewports)(void *self, DxUINT n, const void *vp);
    void      (*RSSetScissorRects)(void *self, DxUINT n, const void *rc);
    void      (*CopySubresourceRegion)(void *self, void *dst, DxUINT dst_sub, DxUINT dx, DxUINT dy, DxUINT dz, void *src, DxUINT src_sub, const DxD3D11_BOX *pSrcBox);
    void      (*CopyResource)(void *self, void *dst, void *src);
    void      (*UpdateSubresource)(void *self, void *dst, DxUINT dst_sub, const DxD3D11_BOX *pDstBox, const void *pSrcData, DxUINT row_pitch, DxUINT depth_pitch);
    void      (*CopyStructureCount)(void *self, void *dst, DxUINT off, void *uav);
    void      (*ClearRenderTargetView)(void *self, void *rtv, const float c[4]);
    void      (*ClearUnorderedAccessViewUint)(void *self, void *uav, const DxUINT v[4]);
    void      (*ClearUnorderedAccessViewFloat)(void *self, void *uav, const float v[4]);
    void      (*ClearDepthStencilView)(void *self, void *dsv, DxUINT fl, float d, uint8_t s);
    void      (*GenerateMips)(void *self, void *srv);
    void      (*SetResourceMinLOD)(void *self, void *res, float lod);
    float     (*GetResourceMinLOD)(void *self, void *res);
    void      (*ResolveSubresource)(void *self, void *dst, DxUINT ds, void *src, DxUINT ss, DxUINT fmt);
    void      (*ExecuteCommandList)(void *self, void *cl, DxBOOL restore);
    void      (*HSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*HSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*HSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*HSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*DSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*DSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*DSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*DSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*CSSetShaderResources)(void *self, DxUINT s, DxUINT n, void *const *v);
    void      (*CSSetUnorderedAccessViews)(void *self, DxUINT s, DxUINT n, void *const *u, const DxUINT *ic);
    void      (*CSSetShader)(void *self, void *sh, void *const *ci, DxUINT nc);
    void      (*CSSetSamplers)(void *self, DxUINT s, DxUINT n, void *const *sp);
    void      (*CSSetConstantBuffers)(void *self, DxUINT s, DxUINT n, void *const *b);
    void      (*VSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*PSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*PSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*PSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*VSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*PSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*IAGetInputLayout)(void *self, void **il);
    void      (*IAGetVertexBuffers)(void *self, DxUINT s, DxUINT n, void **b, DxUINT *st, DxUINT *of);
    void      (*IAGetIndexBuffer)(void *self, void **b, DxUINT *fmt, DxUINT *off);
    void      (*GSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*GSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*IAGetPrimitiveTopology)(void *self, DxUINT *topo);
    void      (*VSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*VSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*GetPredication)(void *self, void **p, DxBOOL *v);
    void      (*GSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*GSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*OMGetRenderTargets)(void *self, DxUINT n, void **r, void **d);
    void      (*OMGetRenderTargetsAndUnorderedAccessViews)(void *self, DxUINT nr, void **r, void **d, DxUINT us, DxUINT nu, void **u);
    void      (*OMGetBlendState)(void *self, void **bs, float bf[4], DxUINT *sm);
    void      (*OMGetDepthStencilState)(void *self, void **ds, DxUINT *sr);
    void      (*SOGetTargets)(void *self, DxUINT n, void **b);
    void      (*RSGetState)(void *self, void **rs);
    void      (*RSGetViewports)(void *self, DxUINT *n, void *vp);
    void      (*RSGetScissorRects)(void *self, DxUINT *n, void *rc);
    void      (*HSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*HSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*HSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*HSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*DSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*DSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*DSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*DSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*CSGetShaderResources)(void *self, DxUINT s, DxUINT n, void **v);
    void      (*CSGetUnorderedAccessViews)(void *self, DxUINT s, DxUINT n, void **u);
    void      (*CSGetShader)(void *self, void **sh, void **ci, DxUINT *nc);
    void      (*CSGetSamplers)(void *self, DxUINT s, DxUINT n, void **sp);
    void      (*CSGetConstantBuffers)(void *self, DxUINT s, DxUINT n, void **b);
    void      (*ClearState)(void *self);
    void      (*Flush)(void *self);
};

static const DxGUID DX_IID_IDXGIDevice  = { 0x54ec77fa, 0x1377, 0x44e6, { 0x8c,0x32,0x88,0xfd,0x5f,0x44,0xc8,0x4c } };
static const DxGUID DX_IID_IDXGIFactory1 = { 0x770aae78, 0xf26f, 0x4dba, { 0xa8,0x29,0x25,0x3c,0x83,0xd1,0xb3,0x87 } };

typedef DxHRESULT (*PFN_CREATE_DXGI_FACTORY1)(const DxGUID *riid, void **ppFactory);
typedef DxHRESULT (*PFN_D3D11_CREATE_DEVICE)(
    void *pAdapter,
    DxUINT DriverType,
    void *Software,
    DxUINT Flags,
    const DxUINT *pFeatureLevels,
    DxUINT FeatureLevels,
    DxUINT SDKVersion,
    DxID3D11Device **ppDevice,
    DxUINT *pFeatureLevel,
    DxID3D11DeviceContext **ppImmediateContext);

/* --------------------------------------------------------------------------
 * Handle & State Tables (matching spl_directx.c generation-tagged handles)
 * -------------------------------------------------------------------------- */

#define DX_RETIRED_ID_CACHE 256u

typedef enum DxHandleKind {
    DX_HANDLE_NONE = 0,
    DX_HANDLE_DEVICE = 1,
    DX_HANDLE_BUFFER = 2,
    DX_HANDLE_FENCE = 5,
    DX_HANDLE_TS_QUERY = 6
} DxHandleKind;

typedef struct DxHandleEntry {
    DxHandleKind kind;
    uint32_t gen;
    void *ptr;
} DxHandleEntry;

typedef struct DxDeviceState {
    int64_t handle;
    int64_t identity;
    DxID3D11Device *device;
    DxID3D11DeviceContext *context;
    DxIUnknown *dl_staging;
    uint64_t dl_staging_bytes;
} DxDeviceState;

typedef struct DxBufferState {
    int64_t handle;
    int64_t dev_handle;
    uint64_t req_bytes;
    uint64_t alloc_bytes;
    DxIUnknown *buf;
    DxIUnknown *uav;
    DxIUnknown *srv;
} DxBufferState;

typedef struct DxSubmission {
    int64_t id;
    int phase;
    DxID3D11Device *device;
    DxID3D11DeviceContext *context;
    DxIUnknown *event_query;
    struct DxSubmission *next;
} DxSubmission;

typedef struct DxFenceState {
    int64_t dev_handle;
    DxID3D11Device *device;
    DxID3D11DeviceContext *context;
    DxIUnknown *event_query;
    int signaled;
} DxFenceState;

typedef struct DxTimestampQueryState {
    int64_t dev_handle;
    DxID3D11Device *device;
    DxID3D11DeviceContext *context;
    DxIUnknown *disjoint_query;
    DxIUnknown *t0_query;
    DxIUnknown *t1_query;
    int state;
} DxTimestampQueryState;

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_runtime_probed = 0;
static int g_runtime_ok = 0;
static void *g_dxgi_mod = NULL;
static void *g_d3d11_mod = NULL;
static PFN_CREATE_DXGI_FACTORY1 g_CreateDXGIFactory1 = NULL;
static PFN_D3D11_CREATE_DEVICE g_D3D11CreateDevice = NULL;

static char g_last_error[2048] = "";

static DxHandleEntry *g_handles = NULL;
static uint32_t g_handles_cap = 0;
static uint32_t g_next_gen = 1;

static DxSubmission *g_submissions = NULL;
static int64_t g_next_sub_id = 1;
static int64_t g_retired_sub_ids[DX_RETIRED_ID_CACHE];
static uint32_t g_retired_sub_cursor = 0;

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

static void *dx_dlopen_dxvk_lib(const char *lib_name) {
    char path[1024];
    const char *env_dir = getenv("SIMPLE_DXVK_LIBDIR");
    const char *dirs[5];
    int i;

    dirs[0] = (env_dir && env_dir[0]) ? env_dir : NULL;
    dirs[1] = "build/dx/prefix/lib";
    dirs[2] = "lib/simple/aarch64-unknown-linux-gnu";
    dirs[3] = "lib/simple/x86_64-unknown-linux-gnu";
    dirs[4] = "/usr/local/lib";

    for (i = 0; i < 5; i++) {
        void *h;
        if (!dirs[i]) continue;
        snprintf(path, sizeof(path), "%s/%s", dirs[i], lib_name);
        h = dlopen(path, RTLD_NOW | RTLD_GLOBAL);
        if (h) return h;
    }
    return dlopen(lib_name, RTLD_NOW | RTLD_GLOBAL);
}

static int dx_ensure_runtime_locked(void) {
    void *sym_dxgi = NULL;
    void *sym_d3d11 = NULL;
    const char *wsi;
    const char *log_lvl;
    if (g_runtime_probed) {
        if (!g_runtime_ok) {
            dx_set_error("libdxvk_dxgi.so / libdxvk_d3d11.so unavailable");
        }
        return g_runtime_ok;
    }
    g_runtime_probed = 1;

    /* Upstream dxvk-native 3.2.1 wsi::init() increments its refcount before
     * checking DXVK_WSI_DRIVER; an unset variable fails call 1 and segfaults on
     * call 2. Default to headless XCB and quiet INFO spam unless overridden. */
    wsi = getenv("DXVK_WSI_DRIVER");
    if (!wsi || !wsi[0]) {
        setenv("DXVK_WSI_DRIVER", "XCB", 1);
    }
    log_lvl = getenv("DXVK_LOG_LEVEL");
    if (!log_lvl || !log_lvl[0]) {
        setenv("DXVK_LOG_LEVEL", "error", 1);
    }

    g_dxgi_mod = dx_dlopen_dxvk_lib("libdxvk_dxgi.so.0");
    if (!g_dxgi_mod) {
        g_dxgi_mod = dx_dlopen_dxvk_lib("libdxvk_dxgi.so");
    }
    if (!g_dxgi_mod) {
        const char *err = dlerror();
        dx_set_error("failed to load libdxvk_dxgi.so: %s", err ? err : "unknown error");
        return 0;
    }
    g_d3d11_mod = dx_dlopen_dxvk_lib("libdxvk_d3d11.so");
    if (!g_d3d11_mod) {
        const char *err = dlerror();
        dx_set_error("failed to load libdxvk_d3d11.so: %s", err ? err : "unknown error");
        return 0;
    }

    sym_dxgi = dlsym(g_dxgi_mod, "CreateDXGIFactory1");
    sym_d3d11 = dlsym(g_d3d11_mod, "D3D11CreateDevice");
    if (!sym_dxgi || !sym_d3d11) {
        dx_set_error("CreateDXGIFactory1 or D3D11CreateDevice symbol missing in dxvk libraries");
        return 0;
    }

    memcpy(&g_CreateDXGIFactory1, &sym_dxgi, sizeof(sym_dxgi));
    memcpy(&g_D3D11CreateDevice, &sym_d3d11, sizeof(sym_d3d11));
    g_runtime_ok = 1;
    return 1;
}

static int64_t dx_handle_alloc_locked(DxHandleKind kind, void *ptr) {
    uint32_t i;
    if (!ptr || kind == DX_HANDLE_NONE) return 0;

    for (i = 0; i < g_handles_cap; i++) {
        if (g_handles[i].kind == DX_HANDLE_NONE) {
            uint32_t gen = g_next_gen++;
            if (g_next_gen == 0) g_next_gen = 1;
            g_handles[i].kind = kind;
            g_handles[i].gen = gen;
            g_handles[i].ptr = ptr;
            return ((int64_t)gen << 32) | (int64_t)(i + 1u);
        }
    }

    {
        uint32_t new_cap = g_handles_cap ? g_handles_cap * 2u : 64u;
        DxHandleEntry *grown = (DxHandleEntry *)realloc(g_handles, (size_t)new_cap * sizeof(DxHandleEntry));
        uint32_t idx;
        uint32_t gen;
        if (!grown) return 0;
        memset(grown + g_handles_cap, 0, (size_t)(new_cap - g_handles_cap) * sizeof(DxHandleEntry));
        g_handles = grown;
        idx = g_handles_cap;
        g_handles_cap = new_cap;
        gen = g_next_gen++;
        if (g_next_gen == 0) g_next_gen = 1;
        g_handles[idx].kind = kind;
        g_handles[idx].gen = gen;
        g_handles[idx].ptr = ptr;
        return ((int64_t)gen << 32) | (int64_t)(idx + 1u);
    }
}

static void *dx_handle_get_locked(int64_t h, DxHandleKind expected_kind) {
    uint32_t slot;
    uint32_t gen;
    if (h <= 0) return NULL;
    slot = (uint32_t)((uint64_t)h & 0xFFFFFFFFu);
    gen = (uint32_t)((uint64_t)h >> 32);
    if (slot == 0 || slot > g_handles_cap) return NULL;
    if (g_handles[slot - 1u].kind != expected_kind) return NULL;
    if (g_handles[slot - 1u].gen != gen) return NULL;
    return g_handles[slot - 1u].ptr;
}

static void *dx_handle_free_locked(int64_t h, DxHandleKind expected_kind) {
    uint32_t slot;
    uint32_t gen;
    void *ptr;
    if (h <= 0) return NULL;
    slot = (uint32_t)((uint64_t)h & 0xFFFFFFFFu);
    gen = (uint32_t)((uint64_t)h >> 32);
    if (slot == 0 || slot > g_handles_cap) return NULL;
    if (g_handles[slot - 1u].kind != expected_kind) return NULL;
    if (g_handles[slot - 1u].gen != gen) return NULL;
    ptr = g_handles[slot - 1u].ptr;
    g_handles[slot - 1u].kind = DX_HANDLE_NONE;
    g_handles[slot - 1u].gen = 0;
    g_handles[slot - 1u].ptr = NULL;
    return ptr;
}

static int dx_is_warp_or_software(const DxDXGI_ADAPTER_DESC1 *desc1) {
    if (!desc1) return 1;
    if (desc1->Flags & DX_DXGI_ADAPTER_FLAG_SOFTWARE) return 1;
    if (desc1->VendorId == 0x1414u && (desc1->DeviceId == 0x008cu || desc1->DeviceId == 0x008du)) {
        return 1;
    }
    return 0;
}

static uint64_t dx_id_hash_u32(uint64_t hash, uint32_t value) {
    hash ^= value;
    return hash * UINT64_C(1099511628211);
}

static int64_t dx_adapter_identity_from_device(DxID3D11Device *device) {
    DxIDXGIDevice *dxgi_device = NULL;
    DxIDXGIAdapter *adapter = NULL;
    DxDXGI_ADAPTER_DESC desc;
    uint64_t hash = UINT64_C(1469598103934665603);
    DxHRESULT hr;

    memset(&desc, 0, sizeof(desc));
    hr = device->lpVtbl->QueryInterface(device, &DX_IID_IDXGIDevice, (void **)&dxgi_device);
    if (DX_FAILED(hr) || !dxgi_device) goto fail;
    hr = dxgi_device->lpVtbl->GetAdapter(dxgi_device, &adapter);
    if (DX_FAILED(hr) || !adapter) goto fail;
    hr = adapter->lpVtbl->GetDesc(adapter, &desc);
    if (DX_FAILED(hr)) goto fail;

    if (desc.VendorId == 0x1414u && (desc.DeviceId == 0x008cu || desc.DeviceId == 0x008du)) goto fail;

    hash = dx_id_hash_u32(hash, desc.VendorId);
    hash = dx_id_hash_u32(hash, desc.DeviceId);
    hash = dx_id_hash_u32(hash, desc.SubSysId);
    hash = dx_id_hash_u32(hash, desc.Revision);
    hash = dx_id_hash_u32(hash, desc.AdapterLuid.LowPart);
    hash = dx_id_hash_u32(hash, (uint32_t)desc.AdapterLuid.HighPart);
    hash &= ((uint64_t)INT64_MAX >> 3);
    if (hash == 0) hash = 1;

    adapter->lpVtbl->Release(adapter);
    dxgi_device->lpVtbl->Release(dxgi_device);
    return (int64_t)hash;

fail:
    if (adapter) adapter->lpVtbl->Release(adapter);
    if (dxgi_device) dxgi_device->lpVtbl->Release(dxgi_device);
    return 0;
}

static DxIDXGIAdapter1 *dx_find_hardware_adapter(int64_t target_idx, int64_t *out_count) {
    DxIDXGIFactory1 *factory = NULL;
    DxIDXGIAdapter1 *found = NULL;
    DxUINT raw_idx = 0;
    int64_t hw_idx = 0;
    DxHRESULT hr;

    if (out_count) *out_count = 0;
    if (!dx_ensure_runtime_locked()) return NULL;

    hr = g_CreateDXGIFactory1(&DX_IID_IDXGIFactory1, (void **)&factory);
    if (DX_FAILED(hr) || !factory) {
        dx_set_error("CreateDXGIFactory1 failed: 0x%08lx", (unsigned long)hr);
        return NULL;
    }

    for (;;) {
        DxIDXGIAdapter1 *adapter = NULL;
        DxDXGI_ADAPTER_DESC1 desc1;
        hr = factory->lpVtbl->EnumAdapters1(factory, raw_idx++, &adapter);
        if (hr == DX_DXGI_ERROR_NOT_FOUND) break;
        if (DX_FAILED(hr) || !adapter) break;
        memset(&desc1, 0, sizeof(desc1));
        if (DX_SUCCEEDED(adapter->lpVtbl->GetDesc1(adapter, &desc1)) && !dx_is_warp_or_software(&desc1)) {
            if (target_idx >= 0 && hw_idx == target_idx && !found) {
                found = adapter;
                hw_idx++;
                continue;
            }
            hw_idx++;
        }
        adapter->lpVtbl->Release(adapter);
    }

    factory->lpVtbl->Release(factory);
    if (out_count) *out_count = hw_idx;
    return found;
}

static void dx_device_release_resources(DxDeviceState *dev) {
    if (!dev) return;
    if (dev->dl_staging) {
        dev->dl_staging->lpVtbl->Release(dev->dl_staging);
        dev->dl_staging = NULL;
        dev->dl_staging_bytes = 0;
    }
    if (dev->context) {
        dev->context->lpVtbl->Release(dev->context);
        dev->context = NULL;
    }
    if (dev->device) {
        dev->device->lpVtbl->Release(dev->device);
        dev->device = NULL;
    }
}

static int dx_ensure_download_staging_locked(DxDeviceState *dev, uint64_t min_bytes) {
    DxD3D11_BUFFER_DESC desc;
    DxIUnknown *staging = NULL;
    DxHRESULT hr;
    uint64_t alloc_bytes = (min_bytes + 3u) & ~(uint64_t)3u;
    if (alloc_bytes < 4096u) alloc_bytes = 4096u;
    if (dev->dl_staging && dev->dl_staging_bytes >= alloc_bytes) return 1;
    if (dev->dl_staging) {
        dev->dl_staging->lpVtbl->Release(dev->dl_staging);
        dev->dl_staging = NULL;
        dev->dl_staging_bytes = 0;
    }
    memset(&desc, 0, sizeof(desc));
    desc.ByteWidth = (DxUINT)alloc_bytes;
    desc.Usage = DX_D3D11_USAGE_STAGING;
    desc.CPUAccessFlags = DX_D3D11_CPU_ACCESS_READ;
    hr = dev->device->lpVtbl->CreateBuffer(dev->device, &desc, NULL, &staging);
    if (DX_FAILED(hr) || !staging) {
        dx_set_error("CreateBuffer(staging) failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }
    dev->dl_staging = staging;
    dev->dl_staging_bytes = alloc_bytes;
    return 1;
}

static int dx_download_buffer_region_locked(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                            int64_t src_byte_off, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st;
    DxD3D11_BOX src_box;
    DxD3D11_MAPPED_SUBRESOURCE mapped;
    DxHRESULT hr;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    buf_st = (DxBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->device || !dev->context || !buf_st || !buf_st->buf) {
        dx_set_error("download_buffer_region: invalid device or buffer");
        return 0;
    }
    if ((uint64_t)src_byte_off + (uint64_t)byte_len > buf_st->alloc_bytes) {
        dx_set_error("download_buffer_region: range [%lld..%lld) exceeds buffer size %llu",
                     (long long)src_byte_off, (long long)(src_byte_off + byte_len),
                     (unsigned long long)buf_st->alloc_bytes);
        return 0;
    }
    if (!dx_ensure_download_staging_locked(dev, (uint64_t)byte_len)) return 0;

    src_box.left = (DxUINT)src_byte_off;
    src_box.top = 0;
    src_box.front = 0;
    src_box.right = (DxUINT)(src_byte_off + byte_len);
    src_box.bottom = 1;
    src_box.back = 1;
    dev->context->lpVtbl->CopySubresourceRegion(dev->context, dev->dl_staging, 0, 0, 0, 0,
                                                 buf_st->buf, 0, &src_box);

    memset(&mapped, 0, sizeof(mapped));
    hr = dev->context->lpVtbl->Map(dev->context, dev->dl_staging, 0, DX_D3D11_MAP_READ, 0, &mapped);
    if (DX_FAILED(hr) || !mapped.pData) {
        dx_set_error("download_buffer_region Map failed: 0x%08lx", (unsigned long)hr);
        return 0;
    }
    memcpy((void *)(uintptr_t)host_ptr, mapped.pData, (size_t)byte_len);
    dev->context->lpVtbl->Unmap(dev->context, dev->dl_staging, 0);
    return 1;
}

static DxSubmission *dx_sub_find_locked(int64_t id) {
    DxSubmission *cur = g_submissions;
    while (cur) {
        if (cur->id == id) return cur;
        cur = cur->next;
    }
    return NULL;
}

static int dx_sub_was_retired_locked(int64_t id) {
    uint32_t i;
    for (i = 0; i < DX_RETIRED_ID_CACHE; i++) {
        if (g_retired_sub_ids[i] == id) return 1;
    }
    return 0;
}

static void dx_sub_note_retired_locked(int64_t id) {
    g_retired_sub_ids[g_retired_sub_cursor % DX_RETIRED_ID_CACHE] = id;
    g_retired_sub_cursor++;
}

static void dx_sub_free_locked(DxSubmission *sub) {
    DxSubmission **pp = &g_submissions;
    while (*pp) {
        if (*pp == sub) {
            *pp = sub->next;
            break;
        }
        pp = &(*pp)->next;
    }
    if (sub->event_query) sub->event_query->lpVtbl->Release(sub->event_query);
    if (sub->context) sub->context->lpVtbl->Release(sub->context);
    if (sub->device) sub->device->lpVtbl->Release(sub->device);
    free(sub);
}

static int dx_sub_poll_locked(DxSubmission *sub) {
    DxHRESULT hr;
    if (!sub) return -1;
    if (sub->phase != SPL_DX_SUBMISSION_SUBMITTED) return sub->phase;
    if (!sub->context || !sub->event_query) return -1;
    hr = sub->context->lpVtbl->GetData(sub->context, sub->event_query, NULL, 0, 0);
    if (hr == DX_S_OK) {
        sub->phase = SPL_DX_SUBMISSION_COMPLETED;
        return SPL_DX_SUBMISSION_COMPLETED;
    }
    if (hr == DX_S_FALSE) return SPL_DX_SUBMISSION_SUBMITTED;
    dx_set_error("poll_submission GetData failed: 0x%08lx", (unsigned long)hr);
    return -1;
}

/* --------------------------------------------------------------------------
 * Exported spl_dx_* Entrypoints (matching spl_directx.h)
 * -------------------------------------------------------------------------- */

int64_t spl_dx_init(void) {
    int ok;
    pthread_mutex_lock(&g_lock);
    ok = dx_ensure_runtime_locked();
    pthread_mutex_unlock(&g_lock);
    return ok ? 1 : 0;
}

int64_t spl_dx_is_available(void) {
    int64_t count = 0;
    pthread_mutex_lock(&g_lock);
    if (dx_ensure_runtime_locked()) {
        DxIDXGIAdapter1 *a = dx_find_hardware_adapter(-1, &count);
        if (a) a->lpVtbl->Release(a);
    }
    pthread_mutex_unlock(&g_lock);
    return count > 0 ? 1 : 0;
}

int64_t spl_dx_adapter_count(void) {
    int64_t count = 0;
    pthread_mutex_lock(&g_lock);
    if (dx_ensure_runtime_locked()) {
        DxIDXGIAdapter1 *a = dx_find_hardware_adapter(-1, &count);
        if (a) a->lpVtbl->Release(a);
    }
    pthread_mutex_unlock(&g_lock);
    return count;
}

int64_t spl_dx_create_device(int64_t adapter_idx) {
    static const DxUINT levels[2] = { DX_D3D_FEATURE_LEVEL_11_1, DX_D3D_FEATURE_LEVEL_11_0 };
    DxIDXGIAdapter1 *adapter = NULL;
    DxDeviceState *dev = NULL;
    DxUINT selected = 0;
    DxHRESULT hr;
    int64_t handle = 0;

    if (adapter_idx < 0) return 0;
    pthread_mutex_lock(&g_lock);
    if (!dx_ensure_runtime_locked()) goto fail;

    adapter = dx_find_hardware_adapter(adapter_idx, NULL);
    if (!adapter) {
        dx_set_error("no non-software DXVK hardware adapter at index %lld", (long long)adapter_idx);
        goto fail;
    }

    dev = (DxDeviceState *)calloc(1, sizeof(DxDeviceState));
    if (!dev) goto fail;

    hr = g_D3D11CreateDevice(adapter, DX_D3D_DRIVER_TYPE_UNKNOWN, NULL,
                             DX_D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                             levels, 2, DX_D3D11_SDK_VERSION,
                             &dev->device, &selected, &dev->context);
    if (hr == DX_E_INVALIDARG) {
        hr = g_D3D11CreateDevice(adapter, DX_D3D_DRIVER_TYPE_UNKNOWN, NULL,
                                 DX_D3D11_CREATE_DEVICE_BGRA_SUPPORT,
                                 &levels[1], 1, DX_D3D11_SDK_VERSION,
                                 &dev->device, &selected, &dev->context);
    }
    adapter->lpVtbl->Release(adapter);
    adapter = NULL;

    if (DX_FAILED(hr) || !dev->device || !dev->context || selected < DX_D3D_FEATURE_LEVEL_11_0) {
        dx_set_error("DXVK D3D11CreateDevice failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    dev->identity = dx_adapter_identity_from_device(dev->device);
    if (dev->identity <= 0) {
        dx_set_error("DXVK adapter rejected by software/identity check");
        goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_DEVICE, dev);
    if (handle <= 0) goto fail;
    dev->handle = handle;
    dx_set_error("");
    pthread_mutex_unlock(&g_lock);
    return handle;

fail:
    if (adapter) adapter->lpVtbl->Release(adapter);
    if (dev) {
        dx_device_release_resources(dev);
        free(dev);
    }
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_device_identity(int64_t dev_h) {
    DxDeviceState *dev;
    int64_t id = 0;
    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (dev) id = dev->identity;
    pthread_mutex_unlock(&g_lock);
    return id;
}

int64_t spl_dx_destroy_device(int64_t dev_h) {
    DxDeviceState *dev;
    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_free_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    dx_device_release_resources(dev);
    free(dev);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_last_error_into(int64_t buf_ptr, int64_t cap) {
    size_t len;
    size_t copy_len;
    char *dst;
    if (buf_ptr == 0 || cap <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    dst = (char *)(uintptr_t)buf_ptr;
    len = strlen(g_last_error);
    copy_len = (len < (size_t)(cap - 1)) ? len : (size_t)(cap - 1);
    if (copy_len > 0) memcpy(dst, g_last_error, copy_len);
    dst[copy_len] = '\0';
    pthread_mutex_unlock(&g_lock);
    return (int64_t)copy_len;
}

int64_t spl_dx_alloc_rw_buffer(int64_t dev_h, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st = NULL;
    uint64_t req_bytes;
    uint64_t alloc_bytes;
    DxUINT num_elems;
    DxD3D11_BUFFER_DESC bdesc;
    DxD3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
    DxD3D11_SHADER_RESOURCE_VIEW_DESC srv_desc;
    DxHRESULT hr;
    int64_t handle = 0;

    if (byte_len <= 0 || (uint64_t)byte_len > (uint64_t)UINT32_MAX - 3u) return 0;
    req_bytes = (uint64_t)byte_len;
    alloc_bytes = (req_bytes + 3u) & ~(uint64_t)3u;
    num_elems = (DxUINT)(alloc_bytes / 4u);
    if (num_elems == 0) return 0;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) {
        dx_set_error("alloc_rw_buffer: invalid device handle");
        goto fail;
    }

    buf_st = (DxBufferState *)calloc(1, sizeof(DxBufferState));
    if (!buf_st) goto fail;
    buf_st->dev_handle = dev_h;
    buf_st->req_bytes = req_bytes;
    buf_st->alloc_bytes = alloc_bytes;

    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.ByteWidth = (DxUINT)alloc_bytes;
    bdesc.Usage = DX_D3D11_USAGE_DEFAULT;
    bdesc.BindFlags = DX_D3D11_BIND_UNORDERED_ACCESS | DX_D3D11_BIND_SHADER_RESOURCE;
    bdesc.CPUAccessFlags = 0;
    bdesc.MiscFlags = DX_D3D11_RESOURCE_MISC_BUFFER_STRUCTURED;
    bdesc.StructureByteStride = 4;

    hr = dev->device->lpVtbl->CreateBuffer(dev->device, &bdesc, NULL, &buf_st->buf);
    if (DX_FAILED(hr) || !buf_st->buf) {
        dx_set_error("CreateBuffer(rw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    memset(&uav_desc, 0, sizeof(uav_desc));
    uav_desc.Format = DX_DXGI_FORMAT_UNKNOWN;
    uav_desc.ViewDimension = DX_D3D11_UAV_DIMENSION_BUFFER;
    uav_desc.u.Buffer.FirstElement = 0;
    uav_desc.u.Buffer.NumElements = num_elems;
    uav_desc.u.Buffer.Flags = 0;
    hr = dev->device->lpVtbl->CreateUnorderedAccessView(dev->device, buf_st->buf, &uav_desc, &buf_st->uav);
    if (DX_FAILED(hr) || !buf_st->uav) {
        dx_set_error("CreateUnorderedAccessView(rw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    memset(&srv_desc, 0, sizeof(srv_desc));
    srv_desc.Format = DX_DXGI_FORMAT_UNKNOWN;
    srv_desc.ViewDimension = DX_D3D11_SRV_DIMENSION_BUFFER;
    srv_desc.u.BufferEx.FirstElement = 0;
    srv_desc.u.BufferEx.NumElements = num_elems;
    srv_desc.u.BufferEx.Flags = 0;
    hr = dev->device->lpVtbl->CreateShaderResourceView(dev->device, buf_st->buf, &srv_desc, &buf_st->srv);
    if (DX_FAILED(hr) || !buf_st->srv) {
        dx_set_error("CreateShaderResourceView(rw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_BUFFER, buf_st);
    if (handle <= 0) goto fail;
    buf_st->handle = handle;
    dx_set_error("");
    pthread_mutex_unlock(&g_lock);
    return handle;

fail:
    if (buf_st) {
        if (buf_st->srv) buf_st->srv->lpVtbl->Release(buf_st->srv);
        if (buf_st->uav) buf_st->uav->lpVtbl->Release(buf_st->uav);
        if (buf_st->buf) buf_st->buf->lpVtbl->Release(buf_st->buf);
        free(buf_st);
    }
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_upload_buffer_offset(int64_t dev_h, int64_t buf_h, int64_t dst_byte_off,
                                    int64_t host_ptr, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st;
    DxD3D11_BOX dst_box;

    if (byte_len == 0) return 1;
    if (dst_byte_off < 0 || byte_len < 0 || host_ptr == 0) return 0;
    if ((uint64_t)byte_len > UINT32_MAX || (uint64_t)dst_byte_off > UINT32_MAX) return 0;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    buf_st = (DxBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !buf_st || !buf_st->buf) {
        dx_set_error("upload_buffer_offset: invalid device or buffer");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if ((uint64_t)dst_byte_off + (uint64_t)byte_len > buf_st->alloc_bytes) {
        dx_set_error("upload_buffer_offset: range [%lld..%lld) exceeds buffer bounds",
                     (long long)dst_byte_off, (long long)(dst_byte_off + byte_len));
        pthread_mutex_unlock(&g_lock);
        return 0;
    }

    if (dst_byte_off == 0 && (uint64_t)byte_len == buf_st->alloc_bytes) {
        dev->context->lpVtbl->UpdateSubresource(dev->context, buf_st->buf, 0, NULL,
                                                 (const void *)(uintptr_t)host_ptr,
                                                 (DxUINT)byte_len, 0);
    } else {
        dst_box.left = (DxUINT)dst_byte_off;
        dst_box.top = 0;
        dst_box.front = 0;
        dst_box.right = (DxUINT)(dst_byte_off + byte_len);
        dst_box.bottom = 1;
        dst_box.back = 1;
        dev->context->lpVtbl->UpdateSubresource(dev->context, buf_st->buf, 0, &dst_box,
                                                 (const void *)(uintptr_t)host_ptr,
                                                 (DxUINT)byte_len, 0);
    }
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_upload_buffer(int64_t dev_h, int64_t buf_h, int64_t host_ptr, int64_t byte_len) {
    return spl_dx_upload_buffer_offset(dev_h, buf_h, 0, host_ptr, byte_len);
}

int64_t spl_dx_download_buffer_region(int64_t dev_h, int64_t buf_h, int64_t host_ptr,
                                      int64_t src_byte_off, int64_t byte_len) {
    int ok;
    if (byte_len == 0) return 1;
    if (src_byte_off < 0 || byte_len < 0 || host_ptr == 0) return 0;
    if ((uint64_t)byte_len > UINT32_MAX || (uint64_t)src_byte_off > UINT32_MAX) return 0;
    pthread_mutex_lock(&g_lock);
    ok = dx_download_buffer_region_locked(dev_h, buf_h, host_ptr, src_byte_off, byte_len);
    pthread_mutex_unlock(&g_lock);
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

    pthread_mutex_lock(&g_lock);
    ok = dx_download_buffer_region_locked(dev_h, buf_h, host_ptr, src_byte_off, byte_len);
    pthread_mutex_unlock(&g_lock);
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
    DxD3D11_BOX src_box;

    if (byte_len == 0) return 1;
    if (byte_len < 0 || (uint64_t)byte_len > UINT32_MAX) return 0;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    dst_st = (DxBufferState *)dx_handle_get_locked(dst_h, DX_HANDLE_BUFFER);
    src_st = (DxBufferState *)dx_handle_get_locked(src_h, DX_HANDLE_BUFFER);
    if (!dev || !dev->context || !dst_st || !src_st) {
        dx_set_error("copy_buffer: invalid device or buffer");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if ((uint64_t)byte_len > dst_st->alloc_bytes || (uint64_t)byte_len > src_st->alloc_bytes) {
        dx_set_error("copy_buffer: byte_len %lld exceeds buffer bounds", (long long)byte_len);
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if ((uint64_t)byte_len == dst_st->alloc_bytes && (uint64_t)byte_len == src_st->alloc_bytes) {
        dev->context->lpVtbl->CopyResource(dev->context, dst_st->buf, src_st->buf);
    } else {
        src_box.left = 0;
        src_box.top = 0;
        src_box.front = 0;
        src_box.right = (DxUINT)byte_len;
        src_box.bottom = 1;
        src_box.back = 1;
        dev->context->lpVtbl->CopySubresourceRegion(dev->context, dst_st->buf, 0, 0, 0, 0,
                                                     src_st->buf, 0, &src_box);
    }
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_free_buffer(int64_t buf_h) {
    DxBufferState *buf_st;
    pthread_mutex_lock(&g_lock);
    buf_st = (DxBufferState *)dx_handle_free_locked(buf_h, DX_HANDLE_BUFFER);
    if (!buf_st) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (buf_st->srv) buf_st->srv->lpVtbl->Release(buf_st->srv);
    if (buf_st->uav) buf_st->uav->lpVtbl->Release(buf_st->uav);
    if (buf_st->buf) buf_st->buf->lpVtbl->Release(buf_st->buf);
    free(buf_st);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_begin_batch(int64_t dev_h) {
    DxDeviceState *dev;
    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    pthread_mutex_unlock(&g_lock);
    return dev ? dev_h : 0;
}

int64_t spl_dx_submit_batch(int64_t dev_h) {
    DxDeviceState *dev;
    DxSubmission *sub = NULL;
    DxD3D11_QUERY_DESC qdesc;
    DxHRESULT hr;
    int64_t id;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("submit_batch: invalid device");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }

    sub = (DxSubmission *)calloc(1, sizeof(DxSubmission));
    if (!sub) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }

    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = DX_D3D11_QUERY_EVENT;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qdesc, &sub->event_query);
    if (DX_FAILED(hr) || !sub->event_query) {
        dx_set_error("CreateQuery(EVENT) failed: 0x%08lx", (unsigned long)hr);
        free(sub);
        pthread_mutex_unlock(&g_lock);
        return 0;
    }

    dev->device->lpVtbl->AddRef(dev->device);
    dev->context->lpVtbl->AddRef(dev->context);
    sub->device = dev->device;
    sub->context = dev->context;

    dev->context->lpVtbl->End(dev->context, sub->event_query);
    dev->context->lpVtbl->Flush(dev->context);

    if (g_next_sub_id <= 0 || g_next_sub_id == INT64_MAX) g_next_sub_id = 1;
    id = g_next_sub_id++;
    sub->id = id;
    sub->phase = SPL_DX_SUBMISSION_SUBMITTED;
    sub->next = g_submissions;
    g_submissions = sub;
    pthread_mutex_unlock(&g_lock);
    return id;
}

int64_t spl_dx_poll_submission(int64_t sub_id) {
    DxSubmission *sub;
    int phase;
    if (sub_id <= 0) return -1;
    pthread_mutex_lock(&g_lock);
    sub = dx_sub_find_locked(sub_id);
    if (!sub && dx_sub_was_retired_locked(sub_id)) {
        pthread_mutex_unlock(&g_lock);
        return SPL_DX_SUBMISSION_RETIRED;
    }
    phase = dx_sub_poll_locked(sub);
    pthread_mutex_unlock(&g_lock);
    return phase;
}

int64_t spl_dx_wait_submission(int64_t sub_id) {
    if (sub_id <= 0) return -1;
    for (;;) {
        DxSubmission *sub;
        DxHRESULT hr;
        pthread_mutex_lock(&g_lock);
        sub = dx_sub_find_locked(sub_id);
        if (!sub) {
            int retired = dx_sub_was_retired_locked(sub_id);
            pthread_mutex_unlock(&g_lock);
            return retired ? SPL_DX_SUBMISSION_RETIRED : -1;
        }
        if (sub->phase != SPL_DX_SUBMISSION_SUBMITTED) {
            if (sub->phase == SPL_DX_SUBMISSION_GPU_FINISHED) {
                sub->phase = SPL_DX_SUBMISSION_COMPLETED;
            }
            int phase = sub->phase;
            pthread_mutex_unlock(&g_lock);
            return phase;
        }
        hr = sub->context->lpVtbl->GetData(sub->context, sub->event_query, NULL, 0, 0);
        if (hr == DX_S_OK) {
            sub->phase = SPL_DX_SUBMISSION_COMPLETED;
            pthread_mutex_unlock(&g_lock);
            return SPL_DX_SUBMISSION_COMPLETED;
        }
        if (DX_FAILED(hr)) {
            dx_set_error("wait_submission GetData failed: 0x%08lx", (unsigned long)hr);
            pthread_mutex_unlock(&g_lock);
            return -1;
        }
        pthread_mutex_unlock(&g_lock);
        sched_yield();
    }
}

int64_t spl_dx_retire_submission(int64_t sub_id) {
    DxSubmission *sub;
    if (sub_id <= 0) return -1;
    pthread_mutex_lock(&g_lock);
    sub = dx_sub_find_locked(sub_id);
    if (!sub) {
        int retired = dx_sub_was_retired_locked(sub_id);
        pthread_mutex_unlock(&g_lock);
        return retired ? SPL_DX_SUBMISSION_RETIRED : -1;
    }
    dx_sub_note_retired_locked(sub->id);
    dx_sub_free_locked(sub);
    pthread_mutex_unlock(&g_lock);
    return SPL_DX_SUBMISSION_RETIRED;
}

/* --------------------------------------------------------------------------
 * Standalone Fences & GPU Timestamp Queries (DXVK D3D11_QUERY_EVENT/TIMESTAMP)
 * -------------------------------------------------------------------------- */

static uint64_t dx_mono_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}

static int dx_poll_query_wait_ms(DxID3D11DeviceContext *ctx, DxIUnknown *query,
                                 void *out_data, DxUINT data_size, uint64_t timeout_ms) {
    uint64_t start_ms = dx_mono_now_ms();
    for (;;) {
        DxHRESULT hr = ctx->lpVtbl->GetData(ctx, query, out_data, data_size,
                                            DX_D3D11_ASYNC_GETDATA_DONOTFLUSH);
        if (hr == DX_S_OK) return 1;
        if (DX_FAILED(hr)) return -1;
        if (timeout_ms == 0 || (dx_mono_now_ms() - start_ms) >= timeout_ms) return 0;
        sched_yield();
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
    DxD3D11_QUERY_DESC qdesc;
    DxIUnknown *q = NULL;
    DxHRESULT hr;
    int ready;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("fence_supported: invalid device");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = DX_D3D11_QUERY_EVENT;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qdesc, &q);
    if (DX_FAILED(hr) || !q) {
        dx_set_error("CreateQuery(EVENT) failed: 0x%08lx", (unsigned long)hr);
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    dev->context->lpVtbl->End(dev->context, q);
    dev->context->lpVtbl->Flush(dev->context);
    ready = dx_poll_query_wait_ms(dev->context, q, NULL, 0, 2000u);
    q->lpVtbl->Release(q);
    pthread_mutex_unlock(&g_lock);
    return (ready == 1) ? 1 : 0;
}

int64_t spl_dx_create_fence(int64_t dev_h) {
    DxDeviceState *dev;
    DxFenceState *fence = NULL;
    DxD3D11_QUERY_DESC qdesc;
    DxHRESULT hr;
    int64_t handle;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("create_fence: invalid device");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    fence = (DxFenceState *)calloc(1, sizeof(DxFenceState));
    if (!fence) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    memset(&qdesc, 0, sizeof(qdesc));
    qdesc.Query = DX_D3D11_QUERY_EVENT;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qdesc, &fence->event_query);
    if (DX_FAILED(hr) || !fence->event_query) {
        dx_set_error("create_fence CreateQuery(EVENT) failed: 0x%08lx", (unsigned long)hr);
        free(fence);
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    dev->device->lpVtbl->AddRef(dev->device);
    dev->context->lpVtbl->AddRef(dev->context);
    fence->dev_handle = dev_h;
    fence->device = dev->device;
    fence->context = dev->context;
    fence->signaled = 0;

    dev->context->lpVtbl->End(dev->context, fence->event_query);
    dev->context->lpVtbl->Flush(dev->context);

    handle = dx_handle_alloc_locked(DX_HANDLE_FENCE, fence);
    if (handle <= 0) {
        fence->event_query->lpVtbl->Release(fence->event_query);
        fence->context->lpVtbl->Release(fence->context);
        fence->device->lpVtbl->Release(fence->device);
        free(fence);
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    pthread_mutex_unlock(&g_lock);
    return handle;
}

int64_t spl_dx_wait_fence(int64_t fence_h, int64_t timeout_ms) {
    uint64_t start_ms;
    if (fence_h <= 0) return -1;
    start_ms = dx_mono_now_ms();
    for (;;) {
        DxFenceState *fence;
        DxHRESULT hr;
        pthread_mutex_lock(&g_lock);
        fence = (DxFenceState *)dx_handle_get_locked(fence_h, DX_HANDLE_FENCE);
        if (!fence || !fence->context || !fence->event_query) {
            dx_set_error("wait_fence: invalid fence handle");
            pthread_mutex_unlock(&g_lock);
            return -1;
        }
        if (fence->signaled) {
            pthread_mutex_unlock(&g_lock);
            return 1;
        }
        hr = fence->context->lpVtbl->GetData(fence->context, fence->event_query,
                                             NULL, 0, DX_D3D11_ASYNC_GETDATA_DONOTFLUSH);
        if (hr == DX_S_OK) {
            fence->signaled = 1;
            pthread_mutex_unlock(&g_lock);
            return 1;
        }
        if (DX_FAILED(hr)) {
            dx_set_error("wait_fence GetData failed: 0x%08lx", (unsigned long)hr);
            pthread_mutex_unlock(&g_lock);
            return -1;
        }
        if (timeout_ms == 0 || (timeout_ms > 0 && (dx_mono_now_ms() - start_ms) >= (uint64_t)timeout_ms)) {
            pthread_mutex_unlock(&g_lock);
            return 0;
        }
        pthread_mutex_unlock(&g_lock);
        sched_yield();
    }
}

int64_t spl_dx_destroy_fence(int64_t fence_h) {
    DxFenceState *fence;
    if (fence_h <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    fence = (DxFenceState *)dx_handle_free_locked(fence_h, DX_HANDLE_FENCE);
    if (!fence) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (fence->event_query) fence->event_query->lpVtbl->Release(fence->event_query);
    if (fence->context) fence->context->lpVtbl->Release(fence->context);
    if (fence->device) fence->device->lpVtbl->Release(fence->device);
    free(fence);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_timestamp_queries_supported(int64_t dev_h) {
    DxDeviceState *dev;
    DxD3D11_QUERY_DESC qd_disjoint, qd_ts;
    DxIUnknown *disjoint_q = NULL;
    DxIUnknown *t0_q = NULL;
    DxIUnknown *t1_q = NULL;
    DxD3D11_QUERY_DATA_TIMESTAMP_DISJOINT ddata;
    uint64_t t0 = 0, t1 = 0;
    DxHRESULT hr;
    int supported = 0;
    int attempt;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("timestamp_queries_supported: invalid device");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }

    memset(&qd_disjoint, 0, sizeof(qd_disjoint));
    qd_disjoint.Query = DX_D3D11_QUERY_TIMESTAMP_DISJOINT;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_disjoint, &disjoint_q);
    if (DX_FAILED(hr) || !disjoint_q) goto done;

    memset(&qd_ts, 0, sizeof(qd_ts));
    qd_ts.Query = DX_D3D11_QUERY_TIMESTAMP;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_ts, &t0_q);
    if (DX_FAILED(hr) || !t0_q) goto done;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_ts, &t1_q);
    if (DX_FAILED(hr) || !t1_q) goto done;

    for (attempt = 0; attempt < 2; attempt++) {
        memset(&ddata, 0, sizeof(ddata));
        t0 = 0;
        t1 = 0;
        dev->context->lpVtbl->Begin(dev->context, disjoint_q);
        dev->context->lpVtbl->End(dev->context, t0_q);
        dev->context->lpVtbl->End(dev->context, t1_q);
        dev->context->lpVtbl->End(dev->context, disjoint_q);
        dev->context->lpVtbl->Flush(dev->context);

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
    if (t1_q) t1_q->lpVtbl->Release(t1_q);
    if (t0_q) t0_q->lpVtbl->Release(t0_q);
    if (disjoint_q) disjoint_q->lpVtbl->Release(disjoint_q);
    pthread_mutex_unlock(&g_lock);
    return supported ? 1 : 0;
}

int64_t spl_dx_create_timestamp_query(int64_t dev_h) {
    DxDeviceState *dev;
    DxTimestampQueryState *ts = NULL;
    DxD3D11_QUERY_DESC qd_disjoint, qd_ts;
    DxHRESULT hr;
    int64_t handle;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device || !dev->context) {
        dx_set_error("create_timestamp_query: invalid device");
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    ts = (DxTimestampQueryState *)calloc(1, sizeof(DxTimestampQueryState));
    if (!ts) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    memset(&qd_disjoint, 0, sizeof(qd_disjoint));
    qd_disjoint.Query = DX_D3D11_QUERY_TIMESTAMP_DISJOINT;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_disjoint, &ts->disjoint_query);
    if (DX_FAILED(hr) || !ts->disjoint_query) goto fail;

    memset(&qd_ts, 0, sizeof(qd_ts));
    qd_ts.Query = DX_D3D11_QUERY_TIMESTAMP;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_ts, &ts->t0_query);
    if (DX_FAILED(hr) || !ts->t0_query) goto fail;
    hr = dev->device->lpVtbl->CreateQuery(dev->device, &qd_ts, &ts->t1_query);
    if (DX_FAILED(hr) || !ts->t1_query) goto fail;

    dev->device->lpVtbl->AddRef(dev->device);
    dev->context->lpVtbl->AddRef(dev->context);
    ts->dev_handle = dev_h;
    ts->device = dev->device;
    ts->context = dev->context;
    ts->state = 0;

    handle = dx_handle_alloc_locked(DX_HANDLE_TS_QUERY, ts);
    if (handle <= 0) goto fail_refs;
    pthread_mutex_unlock(&g_lock);
    return handle;

fail_refs:
    ts->context->lpVtbl->Release(ts->context);
    ts->device->lpVtbl->Release(ts->device);
fail:
    if (ts->t1_query) ts->t1_query->lpVtbl->Release(ts->t1_query);
    if (ts->t0_query) ts->t0_query->lpVtbl->Release(ts->t0_query);
    if (ts->disjoint_query) ts->disjoint_query->lpVtbl->Release(ts->disjoint_query);
    free(ts);
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_begin_timestamp_query(int64_t ts_h) {
    DxTimestampQueryState *ts;
    if (ts_h <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t0_query) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    ts->context->lpVtbl->Begin(ts->context, ts->disjoint_query);
    ts->context->lpVtbl->End(ts->context, ts->t0_query);
    ts->state = 1;
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_end_timestamp_query(int64_t ts_h) {
    DxTimestampQueryState *ts;
    if (ts_h <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t1_query || ts->state != 1) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    ts->context->lpVtbl->End(ts->context, ts->t1_query);
    ts->context->lpVtbl->End(ts->context, ts->disjoint_query);
    ts->context->lpVtbl->Flush(ts->context);
    ts->state = 2;
    pthread_mutex_unlock(&g_lock);
    return 1;
}

int64_t spl_dx_resolve_timestamp_ns(int64_t ts_h, int64_t out_info_ptr) {
    DxTimestampQueryState *ts;
    DxD3D11_QUERY_DATA_TIMESTAMP_DISJOINT ddata;
    uint64_t t0 = 0, t1 = 0;
    int r_d, r_0, r_1;
    int64_t *out_info = (int64_t *)(uintptr_t)out_info_ptr;

    if (out_info) {
        out_info[0] = 0;
        out_info[1] = 0;
        out_info[2] = 0;
        out_info[3] = 0;
    }
    if (ts_h <= 0) return -1;
    pthread_mutex_lock(&g_lock);
    ts = (DxTimestampQueryState *)dx_handle_get_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts || !ts->context || !ts->disjoint_query || !ts->t0_query || !ts->t1_query || ts->state != 2) {
        pthread_mutex_unlock(&g_lock);
        return -1;
    }
    memset(&ddata, 0, sizeof(ddata));
    r_d = dx_poll_query_wait_ms(ts->context, ts->disjoint_query, &ddata, sizeof(ddata), 5000u);
    r_0 = (r_d == 1) ? dx_poll_query_wait_ms(ts->context, ts->t0_query, &t0, sizeof(t0), 5000u) : r_d;
    r_1 = (r_0 == 1) ? dx_poll_query_wait_ms(ts->context, ts->t1_query, &t1, sizeof(t1), 5000u) : r_0;
    pthread_mutex_unlock(&g_lock);

    if (r_d != 1 || r_0 != 1 || r_1 != 1) return 0;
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
    if (ts_h <= 0) return 0;
    pthread_mutex_lock(&g_lock);
    ts = (DxTimestampQueryState *)dx_handle_free_locked(ts_h, DX_HANDLE_TS_QUERY);
    if (!ts) {
        pthread_mutex_unlock(&g_lock);
        return 0;
    }
    if (ts->t1_query) ts->t1_query->lpVtbl->Release(ts->t1_query);
    if (ts->t0_query) ts->t0_query->lpVtbl->Release(ts->t0_query);
    if (ts->disjoint_query) ts->disjoint_query->lpVtbl->Release(ts->disjoint_query);
    if (ts->context) ts->context->lpVtbl->Release(ts->context);
    if (ts->device) ts->device->lpVtbl->Release(ts->device);
    free(ts);
    pthread_mutex_unlock(&g_lock);
    return 1;
}

/* --------------------------------------------------------------------------
 * Windows-Only Features: Clean Fail-Closed Contracts on Linux DXVK
 * -------------------------------------------------------------------------- */

int64_t spl_dx_compile_cs(int64_t dev_h, int64_t hlsl_ptr, int64_t hlsl_len,
                          int64_t entry_ptr, int64_t entry_len) {
    (void)dev_h;
    (void)hlsl_ptr;
    (void)hlsl_len;
    (void)entry_ptr;
    (void)entry_len;
    pthread_mutex_lock(&g_lock);
    dx_set_error("HLSL compute shader compiler (d3dcompiler_47) is not available on Linux DXVK");
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_destroy_cs(int64_t cs_h) {
    (void)cs_h;
    return 0;
}

int64_t spl_dx_register_kernel_slot(int64_t dev_h, int64_t slot_id, int64_t cs_h) {
    (void)dev_h;
    (void)slot_id;
    (void)cs_h;
    return 0;
}

int64_t spl_dx_dispatch_1uav_2srv(int64_t dev_h, int64_t cs_h, int64_t uav0_buf,
                                  int64_t srv0_buf, int64_t srv1_buf,
                                  int64_t cbuf_ptr, int64_t cbuf_bytes,
                                  int64_t packed_grid) {
    (void)dev_h; (void)cs_h; (void)uav0_buf; (void)srv0_buf;
    (void)srv1_buf; (void)cbuf_ptr; (void)cbuf_bytes; (void)packed_grid;
    pthread_mutex_lock(&g_lock);
    dx_set_error("HLSL CS dispatch requires compiled D3D11 compute shaders");
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_dispatch_font_packed(int64_t dev_h, int64_t cs_h, int64_t atlas_srv_buf,
                                    int64_t dst_uav_buf, int64_t params_srv_buf,
                                    int64_t gx, int64_t gy) {
    (void)dev_h; (void)cs_h; (void)atlas_srv_buf; (void)dst_uav_buf;
    (void)params_srv_buf; (void)gx; (void)gy;
    pthread_mutex_lock(&g_lock);
    dx_set_error("HLSL packed font dispatch requires compiled D3D11 compute shaders");
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_run_packed_frame(int64_t dev_h, int64_t fb_buf, int64_t cmds_ptr,
                                int64_t cmd_words, int64_t aux_buf) {
    (void)dev_h; (void)fb_buf; (void)cmds_ptr; (void)cmd_words; (void)aux_buf;
    pthread_mutex_lock(&g_lock);
    dx_set_error("packed HLSL compute frame requires compiled D3D11 compute shaders");
    pthread_mutex_unlock(&g_lock);
    return -1;
}

int64_t spl_dx_create_swapchain_hwnd(int64_t dev_h, int64_t hwnd_val, int64_t w, int64_t h) {
    (void)dev_h; (void)hwnd_val; (void)w; (void)h;
    pthread_mutex_lock(&g_lock);
    dx_set_error("Win32 HWND swapchain is unsupported on Linux DXVK");
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_resize_swapchain(int64_t sc_h, int64_t w, int64_t h) {
    (void)sc_h; (void)w; (void)h;
    return 0;
}

int64_t spl_dx_present_buffer(int64_t sc_h, int64_t fb_buf_h, int64_t w, int64_t h, int64_t vsync) {
    (void)sc_h; (void)fb_buf_h; (void)w; (void)h; (void)vsync;
    return 0;
}

int64_t spl_dx_present_buffer_dirty(int64_t sc_h, int64_t fb_buf_h, int64_t w, int64_t h, int64_t vsync, int64_t dirty_rects_ptr, int64_t dirty_count) {
    (void)sc_h; (void)fb_buf_h; (void)w; (void)h; (void)vsync; (void)dirty_rects_ptr; (void)dirty_count;
    return 0;
}

int64_t spl_dx_destroy_swapchain(int64_t sc_h) {
    (void)sc_h;
    return 0;
}

int64_t spl_dx_device_name_into(int64_t dev_h, int64_t buf_ptr, int64_t cap) {
    (void)dev_h;
    if (buf_ptr && cap > 0) {
        const char *s = "DXVK-Native";
        size_t n = strlen(s);
        size_t cp = (n < (size_t)(cap - 1)) ? n : (size_t)(cap - 1);
        memcpy((char *)(uintptr_t)buf_ptr, s, cp);
        ((char *)(uintptr_t)buf_ptr)[cp] = '\0';
        return (int64_t)cp;
    }
    return 0;
}

int64_t spl_dx_driver_identity_into(int64_t dev_h, int64_t buf_ptr, int64_t cap) {
    (void)dev_h;
    if (buf_ptr && cap > 0) {
        const char *s = "dxvk-native";
        size_t n = strlen(s);
        size_t cp = (n < (size_t)(cap - 1)) ? n : (size_t)(cap - 1);
        memcpy((char *)(uintptr_t)buf_ptr, s, cp);
        ((char *)(uintptr_t)buf_ptr)[cp] = '\0';
        return (int64_t)cp;
    }
    return 0;
}

int64_t spl_dx_device_memory_bytes(int64_t dev_h) { (void)dev_h; return 0; }
int64_t spl_dx_device_feature_level(int64_t dev_h) { (void)dev_h; return 0xB000; }

int64_t spl_dx_wait_idle(int64_t dev_h) {
    int64_t f = spl_dx_create_fence(dev_h);
    int64_t wr;
    if (f <= 0) return 0;
    wr = spl_dx_wait_fence(f, 5000);
    spl_dx_destroy_fence(f);
    return (wr == 1) ? 1 : 0;
}

int64_t spl_dx_wait_fence_ns(int64_t fence, int64_t timeout_ns) {
    int64_t ms = (timeout_ns < 0) ? -1 : (timeout_ns == 0 ? 0 : (timeout_ns + 999999LL) / 1000000LL);
    return spl_dx_wait_fence(fence, ms);
}

int64_t spl_dx_alloc_raw_buffer(int64_t dev_h, int64_t byte_len) {
    DxDeviceState *dev;
    DxBufferState *buf_st = NULL;
    uint64_t req_bytes;
    uint64_t alloc_bytes;
    DxUINT num_elems;
    DxD3D11_BUFFER_DESC bdesc;
    DxD3D11_UNORDERED_ACCESS_VIEW_DESC uav_desc;
    DxD3D11_SHADER_RESOURCE_VIEW_DESC srv_desc;
    DxHRESULT hr;
    int64_t handle = 0;

    if (byte_len <= 0 || (uint64_t)byte_len > (uint64_t)UINT32_MAX - 3u) return 0;
    req_bytes = (uint64_t)byte_len;
    alloc_bytes = (req_bytes + 3u) & ~(uint64_t)3u;
    num_elems = (DxUINT)(alloc_bytes / 4u);
    if (num_elems == 0) return 0;

    pthread_mutex_lock(&g_lock);
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) {
        dx_set_error("alloc_raw_buffer: invalid device handle");
        goto fail;
    }

    buf_st = (DxBufferState *)calloc(1, sizeof(DxBufferState));
    if (!buf_st) goto fail;
    buf_st->dev_handle = dev_h;
    buf_st->req_bytes = req_bytes;
    buf_st->alloc_bytes = alloc_bytes;

    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.ByteWidth = (DxUINT)alloc_bytes;
    bdesc.Usage = DX_D3D11_USAGE_DEFAULT;
    bdesc.BindFlags = DX_D3D11_BIND_UNORDERED_ACCESS | DX_D3D11_BIND_SHADER_RESOURCE;
    bdesc.CPUAccessFlags = 0;
    bdesc.MiscFlags = DX_D3D11_RESOURCE_MISC_BUFFER_RAW;
    bdesc.StructureByteStride = 0;

    hr = dev->device->lpVtbl->CreateBuffer(dev->device, &bdesc, NULL, &buf_st->buf);
    if (DX_FAILED(hr) || !buf_st->buf) {
        dx_set_error("CreateBuffer(raw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    memset(&uav_desc, 0, sizeof(uav_desc));
    uav_desc.Format = DX_DXGI_FORMAT_R32_TYPELESS;
    uav_desc.ViewDimension = DX_D3D11_UAV_DIMENSION_BUFFER;
    uav_desc.u.Buffer.FirstElement = 0;
    uav_desc.u.Buffer.NumElements = num_elems;
    uav_desc.u.Buffer.Flags = DX_D3D11_BUFFER_UAV_FLAG_RAW;
    hr = dev->device->lpVtbl->CreateUnorderedAccessView(dev->device, buf_st->buf, &uav_desc, &buf_st->uav);
    if (DX_FAILED(hr) || !buf_st->uav) {
        dx_set_error("CreateUnorderedAccessView(raw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    memset(&srv_desc, 0, sizeof(srv_desc));
    srv_desc.Format = DX_DXGI_FORMAT_R32_TYPELESS;
    srv_desc.ViewDimension = DX_D3D11_SRV_DIMENSION_BUFFEREX;
    srv_desc.u.BufferEx.FirstElement = 0;
    srv_desc.u.BufferEx.NumElements = num_elems;
    srv_desc.u.BufferEx.Flags = DX_D3D11_BUFFEREX_SRV_FLAG_RAW;
    hr = dev->device->lpVtbl->CreateShaderResourceView(dev->device, buf_st->buf, &srv_desc, &buf_st->srv);
    if (DX_FAILED(hr) || !buf_st->srv) {
        dx_set_error("CreateShaderResourceView(raw) failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_BUFFER, buf_st);
    if (handle <= 0) goto fail;
    buf_st->handle = handle;
    dx_set_error("");
    pthread_mutex_unlock(&g_lock);
    return handle;

fail:
    if (buf_st) {
        if (buf_st->srv) buf_st->srv->lpVtbl->Release(buf_st->srv);
        if (buf_st->uav) buf_st->uav->lpVtbl->Release(buf_st->uav);
        if (buf_st->buf) buf_st->buf->lpVtbl->Release(buf_st->buf);
        free(buf_st);
    }
    pthread_mutex_unlock(&g_lock);
    return 0;
}

int64_t spl_dx_load_cs_dxbc(int64_t dev_h, int64_t dxbc_ptr, int64_t dxbc_len) {
    (void)dev_h; (void)dxbc_ptr; (void)dxbc_len;
    return 0;
}

int64_t spl_dx_dispatch_compute(int64_t dev_h, int64_t cs_h, int64_t uav_ptr, int64_t uav_count, int64_t srv_ptr, int64_t srv_count, int64_t cbuf_ptr, int64_t cbuf_bytes, int64_t gx, int64_t gy, int64_t gz) {
    (void)dev_h; (void)cs_h; (void)uav_ptr; (void)uav_count; (void)srv_ptr; (void)srv_count;
    (void)cbuf_ptr; (void)cbuf_bytes; (void)gx; (void)gy; (void)gz;
    return 0;
}
int64_t spl_dx_dispatch_compute_desc(int64_t dev_h, int64_t cs_h, int64_t desc_ptr) { (void)dev_h; (void)cs_h; (void)desc_ptr; return 0; }

int64_t spl_dx_uav_barrier(int64_t dev_h) { (void)dev_h; return 1; }
int64_t spl_dx_reset_frame_ring(int64_t dev_h) { (void)dev_h; return 1; }

int64_t spl_dx_download_region_u32(int64_t dev_h, int64_t buf_h, int64_t dst_ptr, int64_t buf_width_px, int64_t x, int64_t y, int64_t w, int64_t h) {
    int64_t row;
    if (w == 0 || h == 0) return 1;
    if (dst_ptr == 0 || buf_width_px <= 0 || x < 0 || y < 0 || w < 0 || h < 0 || x + w > buf_width_px) return 0;
    for (row = 0; row < h; row++) {
        int64_t off = ((y + row) * buf_width_px + x) * (int64_t)sizeof(uint32_t);
        int64_t row_dst = dst_ptr + row * w * (int64_t)sizeof(uint32_t);
        if (!spl_dx_download_buffer_region(dev_h, buf_h, row_dst, off, w * (int64_t)sizeof(uint32_t))) {
            return 0;
        }
    }
    return 1;
}

int64_t spl_dx3d_create_buffer(int64_t dev, int64_t byte_len, int64_t bind_flags, int64_t init_ptr) { (void)dev; (void)byte_len; (void)bind_flags; (void)init_ptr; return 0; }
int64_t spl_dx3d_upload_buffer(int64_t dev, int64_t buf, int64_t byte_off, int64_t data_ptr, int64_t byte_len) { (void)dev; (void)buf; (void)byte_off; (void)data_ptr; (void)byte_len; return 0; }
int64_t spl_dx3d_destroy_buffer(int64_t buf) { (void)buf; return 0; }
int64_t spl_dx3d_create_texture2d(int64_t dev, int64_t w, int64_t h, int64_t fmt, int64_t bind_flags, int64_t mip_levels, int64_t init_ptr) { (void)dev; (void)w; (void)h; (void)fmt; (void)bind_flags; (void)mip_levels; (void)init_ptr; return 0; }
int64_t spl_dx3d_create_cubemap(int64_t dev, int64_t size, int64_t fmt, int64_t bind_flags) { (void)dev; (void)size; (void)fmt; (void)bind_flags; return 0; }
int64_t spl_dx3d_destroy_texture(int64_t tex) { (void)tex; return 0; }
int64_t spl_dx3d_create_sampler(int64_t dev, int64_t filter_mode, int64_t address_mode, int64_t cmp_mode) { (void)dev; (void)filter_mode; (void)address_mode; (void)cmp_mode; return 0; }
int64_t spl_dx3d_destroy_sampler(int64_t samp) { (void)samp; return 0; }
int64_t spl_dx3d_compile_vs_ps(int64_t dev, int64_t vs_ptr, int64_t vs_len, int64_t vs_entry_ptr, int64_t vs_entry_len, int64_t ps_ptr, int64_t ps_len, int64_t ps_entry_ptr, int64_t ps_entry_len) { (void)dev; (void)vs_ptr; (void)vs_len; (void)vs_entry_ptr; (void)vs_entry_len; (void)ps_ptr; (void)ps_len; (void)ps_entry_ptr; (void)ps_entry_len; return 0; }
int64_t spl_dx3d_compile_vs_ps_desc(int64_t dev, int64_t desc_ptr) { (void)dev; (void)desc_ptr; return 0; }
int64_t spl_dx3d_destroy_shader_pair(int64_t sp) { (void)sp; return 0; }
int64_t spl_dx3d_create_pipeline(int64_t dev, int64_t shader_pair, int64_t vertex_layout_id, int64_t cull_mode, int64_t depth_mode, int64_t blend_mode, int64_t topology) { (void)dev; (void)shader_pair; (void)vertex_layout_id; (void)cull_mode; (void)depth_mode; (void)blend_mode; (void)topology; return 0; }
int64_t spl_dx3d_destroy_pipeline(int64_t pipe) { (void)pipe; return 0; }
int64_t spl_dx3d_create_render_target(int64_t dev, int64_t color_tex, int64_t depth_tex) { (void)dev; (void)color_tex; (void)depth_tex; return 0; }
int64_t spl_dx3d_destroy_render_target(int64_t rt) { (void)rt; return 0; }
int64_t spl_dx3d_execute_command_stream(int64_t dev, int64_t cmds_ptr, int64_t word_count) { (void)dev; (void)cmds_ptr; (void)word_count; return -1; }
int64_t spl_dx3d_readback_texture(int64_t dev, int64_t tex, int64_t dst_ptr, int64_t dst_bytes) { (void)dev; (void)tex; (void)dst_ptr; (void)dst_bytes; return 0; }
int64_t spl_dx3d_present_texture(int64_t sc, int64_t tex, int64_t vsync) { (void)sc; (void)tex; (void)vsync; return 0; }
const struct SimpleGpuProviderAbiV1 *simple_gpu_provider_v1_entry(void) { return NULL; }
const struct SimpleGpuProviderAbiV1 *simple_gpu_provider_query_v1(void) { return NULL; }
int64_t rt_simple_gpu_provider_abi_version(void) { return 1; }
int64_t rt_simple_gpu_provider_backend_bits(void) { return 8; }
