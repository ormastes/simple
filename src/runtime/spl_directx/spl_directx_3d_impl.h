/* Internal 3D graphics ABI (spl_dx3d_*) and SimpleGpuProviderAbiV1
 * implementation included at the bottom of spl_directx.c.
 * Shares DxDeviceState (device/context/locks/handle table/shader cache).
 */
#ifndef SPL_DIRECTX_3D_IMPL_H
#define SPL_DIRECTX_3D_IMPL_H

#include "../simple_gpu_provider_abi_v1.h"

typedef struct Dx3dBufferState {
    int64_t dev_handle;
    ID3D11Buffer *buf;
    ID3D11ShaderResourceView *srv;
    ID3D11UnorderedAccessView *uav;
    uint64_t byte_len;
    int64_t bind_flags;
} Dx3dBufferState;

typedef struct Dx3dTextureState {
    int64_t dev_handle;
    ID3D11Texture2D *tex;
    ID3D11ShaderResourceView *srv;
    ID3D11RenderTargetView *rtv;
    ID3D11DepthStencilView *dsv;
    ID3D11UnorderedAccessView *uav;
    uint32_t w;
    uint32_t h;
    int64_t fmt;
    DXGI_FORMAT dxgi_fmt;
    uint32_t mip_levels;
    uint32_t array_size;
    int64_t bind_flags;
} Dx3dTextureState;

typedef struct Dx3dSamplerState {
    int64_t dev_handle;
    ID3D11SamplerState *sampler;
} Dx3dSamplerState;

typedef struct Dx3dShaderPairState {
    int64_t dev_handle;
    ID3D11VertexShader *vs;
    ID3D11PixelShader *ps;
    uint8_t *vs_bc;
    size_t vs_bc_len;
} Dx3dShaderPairState;

typedef struct Dx3dPipelineState {
    int64_t dev_handle;
    ID3D11VertexShader *vs;
    ID3D11PixelShader *ps;
    ID3D11InputLayout *il;
    ID3D11RasterizerState *rs;
    ID3D11DepthStencilState *dss;
    ID3D11BlendState *bs;
    D3D11_PRIMITIVE_TOPOLOGY topo;
} Dx3dPipelineState;

typedef struct Dx3dRenderTargetState {
    int64_t dev_handle;
    ID3D11RenderTargetView *rtv;
    ID3D11DepthStencilView *dsv;
    uint32_t w;
    uint32_t h;
} Dx3dRenderTargetState;

static DXGI_FORMAT dx3d_tex_dxgi_format(int64_t fmt) {
    switch (fmt) {
        case SPL_DX3D_FMT_RGBA8_UNORM:       return DXGI_FORMAT_R8G8B8A8_UNORM;
        case SPL_DX3D_FMT_BGRA8_UNORM:       return DXGI_FORMAT_B8G8R8A8_UNORM;
        case SPL_DX3D_FMT_RGBA16_FLOAT:      return DXGI_FORMAT_R16G16B16A16_FLOAT;
        case SPL_DX3D_FMT_R32_FLOAT:         return DXGI_FORMAT_R32_FLOAT;
        case SPL_DX3D_FMT_D24_UNORM_S8_UINT: return DXGI_FORMAT_R24G8_TYPELESS;
        case SPL_DX3D_FMT_D32_FLOAT:         return DXGI_FORMAT_R32_TYPELESS;
        case SPL_DX3D_FMT_R8_UNORM:          return DXGI_FORMAT_R8_UNORM;
        default:                             return DXGI_FORMAT_UNKNOWN;
    }
}

static uint32_t dx3d_fmt_bpp(int64_t fmt) {
    switch (fmt) {
        case SPL_DX3D_FMT_RGBA8_UNORM:       return 4u;
        case SPL_DX3D_FMT_BGRA8_UNORM:       return 4u;
        case SPL_DX3D_FMT_RGBA16_FLOAT:      return 8u;
        case SPL_DX3D_FMT_R32_FLOAT:         return 4u;
        case SPL_DX3D_FMT_D24_UNORM_S8_UINT: return 4u;
        case SPL_DX3D_FMT_D32_FLOAT:         return 4u;
        case SPL_DX3D_FMT_R8_UNORM:          return 1u;
        default:                             return 4u;
    }
}

static int dx3d_is_depth_fmt(int64_t fmt) {
    return fmt == SPL_DX3D_FMT_D24_UNORM_S8_UINT || fmt == SPL_DX3D_FMT_D32_FLOAT;
}

static int64_t dx3d_pack_i64(uint32_t lo, uint32_t hi) {
    return (int64_t)(((uint64_t)hi << 32) | (uint64_t)lo);
}

static float dx3d_bits_f32(uint32_t bits) {
    float f = 0.0f;
    memcpy(&f, &bits, sizeof(f));
    return f;
}

int64_t spl_dx3d_create_buffer(int64_t dev_h, int64_t byte_len, int64_t bind_flags, int64_t init_ptr) {
    DxDeviceState *dev;
    Dx3dBufferState *st = NULL;
    D3D11_BUFFER_DESC desc;
    D3D11_SUBRESOURCE_DATA init_data;
    UINT d3d_bind = 0;
    UINT misc = 0;
    UINT alloc_bytes;
    HRESULT hr;
    int64_t handle;

    if (byte_len <= 0 || (uint64_t)byte_len > UINT32_MAX - 16u) return 0;
    alloc_bytes = (UINT)byte_len;
    if (bind_flags & SPL_DX3D_BIND_CB) {
        alloc_bytes = (alloc_bytes + 15u) & ~15u;
        d3d_bind |= D3D11_BIND_CONSTANT_BUFFER;
    } else {
        if (bind_flags & SPL_DX3D_BIND_VB)  d3d_bind |= D3D11_BIND_VERTEX_BUFFER;
        if (bind_flags & SPL_DX3D_BIND_IB)  d3d_bind |= D3D11_BIND_INDEX_BUFFER;
        if (bind_flags & SPL_DX3D_BIND_SRV) d3d_bind |= D3D11_BIND_SHADER_RESOURCE;
        if (bind_flags & SPL_DX3D_BIND_UAV) d3d_bind |= D3D11_BIND_UNORDERED_ACCESS;
        if ((bind_flags & (SPL_DX3D_BIND_SRV | SPL_DX3D_BIND_UAV)) != 0) {
            alloc_bytes = (alloc_bytes + 3u) & ~3u;
            misc |= D3D11_RESOURCE_MISC_BUFFER_ALLOW_RAW_VIEWS;
        }
    }
    if (d3d_bind == 0) return 0;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) {
        dx_set_error("dx3d_create_buffer: invalid device");
        dx_leave();
        return 0;
    }

    st = (Dx3dBufferState *)calloc(1, sizeof(Dx3dBufferState));
    if (!st) { dx_leave(); return 0; }
    st->dev_handle = dev_h;
    st->byte_len = alloc_bytes;
    st->bind_flags = bind_flags;

    memset(&desc, 0, sizeof(desc));
    desc.ByteWidth = alloc_bytes;
    desc.Usage = D3D11_USAGE_DEFAULT;
    desc.BindFlags = d3d_bind;
    desc.CPUAccessFlags = 0;
    desc.MiscFlags = misc;

    void *padded_init = NULL;
    if (init_ptr != 0 && (uint64_t)byte_len < (uint64_t)alloc_bytes) {
        padded_init = calloc(1, alloc_bytes);
        if (!padded_init) {
            dx_set_error("dx3d_create_buffer: OOM allocating padded init");
            free(st);
            dx_leave();
            return 0;
        }
        memcpy(padded_init, (const void *)(uintptr_t)init_ptr, (size_t)byte_len);
    }
    memset(&init_data, 0, sizeof(init_data));
    init_data.pSysMem = padded_init ? padded_init : (const void *)(uintptr_t)init_ptr;

    hr = ID3D11Device_CreateBuffer(dev->device, &desc, (init_ptr != 0) ? &init_data : NULL, &st->buf);
    if (padded_init) free(padded_init);
    if (FAILED(hr) || !st->buf) {
        dx_set_error("dx3d_create_buffer failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }
    if (bind_flags & SPL_DX3D_BIND_SRV) {
        D3D11_SHADER_RESOURCE_VIEW_DESC sdesc;
        memset(&sdesc, 0, sizeof(sdesc));
        sdesc.Format = DXGI_FORMAT_R32_TYPELESS;
        sdesc.ViewDimension = D3D11_SRV_DIMENSION_BUFFEREX;
        sdesc.BufferEx.NumElements = alloc_bytes / 4u;
        sdesc.BufferEx.Flags = D3D11_BUFFEREX_SRV_FLAG_RAW;
        hr = ID3D11Device_CreateShaderResourceView(dev->device, (ID3D11Resource *)st->buf, &sdesc, &st->srv);
        if (FAILED(hr)) goto fail;
    }
    if (bind_flags & SPL_DX3D_BIND_UAV) {
        D3D11_UNORDERED_ACCESS_VIEW_DESC udesc;
        memset(&udesc, 0, sizeof(udesc));
        udesc.Format = DXGI_FORMAT_R32_TYPELESS;
        udesc.ViewDimension = D3D11_UAV_DIMENSION_BUFFER;
        udesc.Buffer.NumElements = alloc_bytes / 4u;
        udesc.Buffer.Flags = D3D11_BUFFER_UAV_FLAG_RAW;
        hr = ID3D11Device_CreateUnorderedAccessView(dev->device, (ID3D11Resource *)st->buf, &udesc, &st->uav);
        if (FAILED(hr)) goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_3D_BUFFER, st);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (st->uav) ID3D11UnorderedAccessView_Release(st->uav);
    if (st->srv) ID3D11ShaderResourceView_Release(st->srv);
    if (st->buf) ID3D11Buffer_Release(st->buf);
    free(st);
    dx_leave();
    return 0;
}

int64_t spl_dx3d_upload_buffer(int64_t dev_h, int64_t buf_h, int64_t byte_off, int64_t data_ptr, int64_t byte_len) {
    DxDeviceState *dev;
    Dx3dBufferState *st;
    D3D11_BOX box;

    if (byte_len == 0) return 1;
    if (byte_off < 0 || byte_len < 0 || data_ptr == 0) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    st = (Dx3dBufferState *)dx_handle_get_locked(buf_h, DX_HANDLE_3D_BUFFER);
    if (!dev || !dev->context || !st || !st->buf) {
        dx_set_error("dx3d_upload_buffer: invalid handle");
        dx_leave();
        return 0;
    }
    if ((uint64_t)byte_off + (uint64_t)byte_len > st->byte_len) {
        dx_set_error("dx3d_upload_buffer: range exceeds buffer size");
        dx_leave();
        return 0;
    }
    if ((st->bind_flags & SPL_DX3D_BIND_CB) != 0) {
        if (byte_off != 0) {
            dx_set_error("dx3d_upload_buffer: constant buffer requires byte_off == 0");
            dx_leave();
            return 0;
        }
        if ((uint64_t)byte_len < (uint64_t)st->byte_len) {
            void *padded = calloc(1, st->byte_len);
            if (!padded) {
                dx_set_error("dx3d_upload_buffer: OOM allocating CB upload buffer");
                dx_leave();
                return 0;
            }
            memcpy(padded, (const void *)(uintptr_t)data_ptr, (size_t)byte_len);
            ID3D11DeviceContext_UpdateSubresource(dev->context, (ID3D11Resource *)st->buf, 0, NULL,
                                                  padded, 0, 0);
            free(padded);
        } else {
            ID3D11DeviceContext_UpdateSubresource(dev->context, (ID3D11Resource *)st->buf, 0, NULL,
                                                  (const void *)(uintptr_t)data_ptr, 0, 0);
        }
    } else if (byte_off == 0 && (uint64_t)byte_len == st->byte_len) {
        ID3D11DeviceContext_UpdateSubresource(dev->context, (ID3D11Resource *)st->buf, 0, NULL,
                                              (const void *)(uintptr_t)data_ptr, 0, 0);
    } else {
        box.left = (UINT)byte_off;
        box.top = 0;
        box.front = 0;
        box.right = (UINT)(byte_off + byte_len);
        box.bottom = 1;
        box.back = 1;
        ID3D11DeviceContext_UpdateSubresource(dev->context, (ID3D11Resource *)st->buf, 0, &box,
                                              (const void *)(uintptr_t)data_ptr, 0, 0);
    }
    dx_leave();
    return 1;
}

int64_t spl_dx3d_destroy_buffer(int64_t buf_h) {
    Dx3dBufferState *st;
    if (!dx_enter()) return 0;
    st = (Dx3dBufferState *)dx_handle_free_locked(buf_h, DX_HANDLE_3D_BUFFER);
    if (!st) { dx_leave(); return 0; }
    if (st->uav) ID3D11UnorderedAccessView_Release(st->uav);
    if (st->srv) ID3D11ShaderResourceView_Release(st->srv);
    if (st->buf) ID3D11Buffer_Release(st->buf);
    free(st);
    dx_leave();
    return 1;
}

static int64_t dx3d_create_tex_common(int64_t dev_h, int64_t w, int64_t h, int64_t fmt,
                                      int64_t bind_flags, int64_t mip_levels,
                                      int64_t array_size, int64_t is_cube, int64_t init_ptr) {
    DxDeviceState *dev;
    Dx3dTextureState *st = NULL;
    DXGI_FORMAT tex_fmt = dx3d_tex_dxgi_format(fmt);
    D3D11_TEXTURE2D_DESC tdesc;
    D3D11_SUBRESOURCE_DATA init_data;
    UINT d3d_bind = 0;
    UINT mips = (mip_levels > 0) ? (UINT)mip_levels : 1u;
    HRESULT hr;
    int64_t handle;

    if (tex_fmt == DXGI_FORMAT_UNKNOWN || w <= 0 || h <= 0 || w > 16384 || h > 16384) return 0;
    if (bind_flags & SPL_DX3D_BIND_SRV) d3d_bind |= D3D11_BIND_SHADER_RESOURCE;
    if (bind_flags & SPL_DX3D_BIND_RTV) d3d_bind |= D3D11_BIND_RENDER_TARGET;
    if (bind_flags & SPL_DX3D_BIND_DSV) d3d_bind |= D3D11_BIND_DEPTH_STENCIL;
    if (bind_flags & SPL_DX3D_BIND_UAV) d3d_bind |= D3D11_BIND_UNORDERED_ACCESS;
    if (dx3d_is_depth_fmt(fmt)) d3d_bind |= D3D11_BIND_DEPTH_STENCIL;
    if (d3d_bind == 0) d3d_bind = D3D11_BIND_SHADER_RESOURCE;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }

    st = (Dx3dTextureState *)calloc(1, sizeof(Dx3dTextureState));
    if (!st) { dx_leave(); return 0; }
    st->dev_handle = dev_h;
    st->w = (uint32_t)w;
    st->h = (uint32_t)h;
    st->fmt = fmt;
    st->dxgi_fmt = tex_fmt;
    st->mip_levels = mips;
    st->array_size = (uint32_t)array_size;
    st->bind_flags = bind_flags;

    memset(&tdesc, 0, sizeof(tdesc));
    tdesc.Width = (UINT)w;
    tdesc.Height = (UINT)h;
    tdesc.MipLevels = mips;
    tdesc.ArraySize = (UINT)array_size;
    tdesc.Format = tex_fmt;
    tdesc.SampleDesc.Count = 1;
    tdesc.Usage = D3D11_USAGE_DEFAULT;
    tdesc.BindFlags = d3d_bind;
    if (is_cube) tdesc.MiscFlags |= D3D11_RESOURCE_MISC_TEXTURECUBE;

    memset(&init_data, 0, sizeof(init_data));
    init_data.pSysMem = (const void *)(uintptr_t)init_ptr;
    init_data.SysMemPitch = (UINT)w * dx3d_fmt_bpp(fmt);

    hr = ID3D11Device_CreateTexture2D(dev->device, &tdesc,
                                      (init_ptr != 0 && mips == 1u && array_size == 1) ? &init_data : NULL,
                                      &st->tex);
    if (FAILED(hr) || !st->tex) {
        dx_set_error("dx3d CreateTexture2D failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }
    if (d3d_bind & D3D11_BIND_SHADER_RESOURCE) {
        D3D11_SHADER_RESOURCE_VIEW_DESC sdesc;
        memset(&sdesc, 0, sizeof(sdesc));
        sdesc.Format = (fmt == SPL_DX3D_FMT_D24_UNORM_S8_UINT) ? DXGI_FORMAT_R24_UNORM_X8_TYPELESS
                     : (fmt == SPL_DX3D_FMT_D32_FLOAT) ? DXGI_FORMAT_R32_FLOAT : tex_fmt;
        if (is_cube) {
            sdesc.ViewDimension = D3D11_SRV_DIMENSION_TEXTURECUBE;
            sdesc.TextureCube.MipLevels = mips;
        } else {
            sdesc.ViewDimension = D3D11_SRV_DIMENSION_TEXTURE2D;
            sdesc.Texture2D.MipLevels = mips;
        }
        hr = ID3D11Device_CreateShaderResourceView(dev->device, (ID3D11Resource *)st->tex, &sdesc, &st->srv);
        if (FAILED(hr)) goto fail;
    }
    if (d3d_bind & D3D11_BIND_RENDER_TARGET) {
        hr = ID3D11Device_CreateRenderTargetView(dev->device, (ID3D11Resource *)st->tex, NULL, &st->rtv);
        if (FAILED(hr)) goto fail;
    }
    if (d3d_bind & D3D11_BIND_DEPTH_STENCIL) {
        D3D11_DEPTH_STENCIL_VIEW_DESC ddesc;
        memset(&ddesc, 0, sizeof(ddesc));
        ddesc.Format = (fmt == SPL_DX3D_FMT_D32_FLOAT) ? DXGI_FORMAT_D32_FLOAT : DXGI_FORMAT_D24_UNORM_S8_UINT;
        if (array_size > 1) {
            ddesc.ViewDimension = D3D11_DSV_DIMENSION_TEXTURE2DARRAY;
            ddesc.Texture2DArray.MipSlice = 0;
            ddesc.Texture2DArray.FirstArraySlice = 0;
            ddesc.Texture2DArray.ArraySize = (UINT)array_size;
        } else {
            ddesc.ViewDimension = D3D11_DSV_DIMENSION_TEXTURE2D;
        }
        hr = ID3D11Device_CreateDepthStencilView(dev->device, (ID3D11Resource *)st->tex, &ddesc, &st->dsv);
        if (FAILED(hr)) goto fail;
    }
    if (d3d_bind & D3D11_BIND_UNORDERED_ACCESS) {
        hr = ID3D11Device_CreateUnorderedAccessView(dev->device, (ID3D11Resource *)st->tex, NULL, &st->uav);
        if (FAILED(hr)) goto fail;
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_3D_TEXTURE, st);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (st->uav) ID3D11UnorderedAccessView_Release(st->uav);
    if (st->dsv) ID3D11DepthStencilView_Release(st->dsv);
    if (st->rtv) ID3D11RenderTargetView_Release(st->rtv);
    if (st->srv) ID3D11ShaderResourceView_Release(st->srv);
    if (st->tex) ID3D11Texture2D_Release(st->tex);
    free(st);
    dx_leave();
    return 0;
}

int64_t spl_dx3d_create_texture2d(int64_t dev_h, int64_t w, int64_t h, int64_t fmt,
                                  int64_t bind_flags, int64_t mip_levels, int64_t init_ptr) {
    return dx3d_create_tex_common(dev_h, w, h, fmt, bind_flags, mip_levels, 1, 0, init_ptr);
}

int64_t spl_dx3d_create_cubemap(int64_t dev_h, int64_t size, int64_t fmt, int64_t bind_flags) {
    return dx3d_create_tex_common(dev_h, size, size, fmt, bind_flags, 1, 6, 1, 0);
}

int64_t spl_dx3d_destroy_texture(int64_t tex_h) {
    Dx3dTextureState *st;
    if (!dx_enter()) return 0;
    st = (Dx3dTextureState *)dx_handle_free_locked(tex_h, DX_HANDLE_3D_TEXTURE);
    if (!st) { dx_leave(); return 0; }
    if (st->uav) ID3D11UnorderedAccessView_Release(st->uav);
    if (st->dsv) ID3D11DepthStencilView_Release(st->dsv);
    if (st->rtv) ID3D11RenderTargetView_Release(st->rtv);
    if (st->srv) ID3D11ShaderResourceView_Release(st->srv);
    if (st->tex) ID3D11Texture2D_Release(st->tex);
    free(st);
    dx_leave();
    return 1;
}

int64_t spl_dx3d_create_sampler(int64_t dev_h, int64_t filter_mode, int64_t address_mode, int64_t cmp_mode) {
    DxDeviceState *dev;
    Dx3dSamplerState *st;
    D3D11_SAMPLER_DESC sdesc;
    D3D11_TEXTURE_ADDRESS_MODE addr;
    HRESULT hr;
    int64_t handle;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }

    st = (Dx3dSamplerState *)calloc(1, sizeof(Dx3dSamplerState));
    if (!st) { dx_leave(); return 0; }
    st->dev_handle = dev_h;

    memset(&sdesc, 0, sizeof(sdesc));
    if (cmp_mode != 0) {
        sdesc.Filter = D3D11_FILTER_COMPARISON_MIN_MAG_LINEAR_MIP_POINT;
        sdesc.ComparisonFunc = D3D11_COMPARISON_LESS_EQUAL;
    } else if (filter_mode == 0) {
        sdesc.Filter = D3D11_FILTER_MIN_MAG_MIP_POINT;
        sdesc.ComparisonFunc = D3D11_COMPARISON_NEVER;
    } else if (filter_mode == 2) {
        sdesc.Filter = D3D11_FILTER_ANISOTROPIC;
        sdesc.MaxAnisotropy = 8;
        sdesc.ComparisonFunc = D3D11_COMPARISON_NEVER;
    } else {
        sdesc.Filter = D3D11_FILTER_MIN_MAG_MIP_LINEAR;
        sdesc.ComparisonFunc = D3D11_COMPARISON_NEVER;
    }
    addr = (address_mode == 0) ? D3D11_TEXTURE_ADDRESS_WRAP
         : (address_mode == 2) ? D3D11_TEXTURE_ADDRESS_MIRROR
         : (address_mode == 3) ? D3D11_TEXTURE_ADDRESS_BORDER
         : D3D11_TEXTURE_ADDRESS_CLAMP;
    sdesc.AddressU = addr;
    sdesc.AddressV = addr;
    sdesc.AddressW = addr;
    sdesc.BorderColor[0] = 1.0f;
    sdesc.BorderColor[1] = 1.0f;
    sdesc.BorderColor[2] = 1.0f;
    sdesc.BorderColor[3] = 1.0f;
    sdesc.MaxLOD = D3D11_FLOAT32_MAX;

    hr = ID3D11Device_CreateSamplerState(dev->device, &sdesc, &st->sampler);
    if (FAILED(hr) || !st->sampler) { free(st); dx_leave(); return 0; }
    handle = dx_handle_alloc_locked(DX_HANDLE_3D_SAMPLER, st);
    if (handle <= 0) { ID3D11SamplerState_Release(st->sampler); free(st); dx_leave(); return 0; }
    dx_leave();
    return handle;
}

int64_t spl_dx3d_destroy_sampler(int64_t samp_h) {
    Dx3dSamplerState *st;
    if (!dx_enter()) return 0;
    st = (Dx3dSamplerState *)dx_handle_free_locked(samp_h, DX_HANDLE_3D_SAMPLER);
    if (!st) { dx_leave(); return 0; }
    if (st->sampler) ID3D11SamplerState_Release(st->sampler);
    free(st);
    dx_leave();
    return 1;
}

int64_t spl_dx3d_compile_vs_ps(int64_t dev_h, int64_t vs_ptr, int64_t vs_len,
                               int64_t vs_entry_ptr, int64_t vs_entry_len,
                               int64_t ps_ptr, int64_t ps_len,
                               int64_t ps_entry_ptr, int64_t ps_entry_len) {
    DxDeviceState *dev;
    Dx3dShaderPairState *sp = NULL;
    uint8_t *ps_bc = NULL;
    size_t ps_bc_len = 0;
    HRESULT hr;
    int64_t handle;

    if (vs_ptr == 0 || vs_len <= 0 || vs_entry_ptr == 0 || vs_entry_len <= 0) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }

    sp = (Dx3dShaderPairState *)calloc(1, sizeof(Dx3dShaderPairState));
    if (!sp) { dx_leave(); return 0; }
    sp->dev_handle = dev_h;

    if (!dx_compile_hlsl_cached((const char *)(uintptr_t)vs_ptr, (size_t)vs_len,
                                (const char *)(uintptr_t)vs_entry_ptr, (size_t)vs_entry_len,
                                "vs_5_0", &sp->vs_bc, &sp->vs_bc_len)) {
        goto fail;
    }
    hr = ID3D11Device_CreateVertexShader(dev->device, sp->vs_bc, sp->vs_bc_len, NULL, &sp->vs);
    if (FAILED(hr) || !sp->vs) {
        dx_set_error("dx3d CreateVertexShader failed: 0x%08lx", (unsigned long)hr);
        goto fail;
    }

    if (ps_ptr != 0 && ps_len > 0 && ps_entry_ptr != 0 && ps_entry_len > 0) {
        if (!dx_compile_hlsl_cached((const char *)(uintptr_t)ps_ptr, (size_t)ps_len,
                                    (const char *)(uintptr_t)ps_entry_ptr, (size_t)ps_entry_len,
                                    "ps_5_0", &ps_bc, &ps_bc_len)) {
            goto fail;
        }
        hr = ID3D11Device_CreatePixelShader(dev->device, ps_bc, ps_bc_len, NULL, &sp->ps);
        free(ps_bc);
        ps_bc = NULL;
        if (FAILED(hr) || !sp->ps) {
            dx_set_error("dx3d CreatePixelShader failed: 0x%08lx", (unsigned long)hr);
            goto fail;
        }
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_3D_SHADER_PAIR, sp);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (ps_bc) free(ps_bc);
    if (sp->ps) ID3D11PixelShader_Release(sp->ps);
    if (sp->vs) ID3D11VertexShader_Release(sp->vs);
    if (sp->vs_bc) free(sp->vs_bc);
    free(sp);
    dx_leave();
    return 0;
}

int64_t spl_dx3d_compile_vs_ps_desc(int64_t dev_h, int64_t desc_ptr) {
    const int64_t *d = (const int64_t *)(uintptr_t)desc_ptr;
    if (!d) return 0;
    return spl_dx3d_compile_vs_ps(dev_h, d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]);
}

int64_t spl_dx3d_destroy_shader_pair(int64_t sp_h) {
    Dx3dShaderPairState *sp;
    if (!dx_enter()) return 0;
    sp = (Dx3dShaderPairState *)dx_handle_free_locked(sp_h, DX_HANDLE_3D_SHADER_PAIR);
    if (!sp) { dx_leave(); return 0; }
    if (sp->ps) ID3D11PixelShader_Release(sp->ps);
    if (sp->vs) ID3D11VertexShader_Release(sp->vs);
    if (sp->vs_bc) free(sp->vs_bc);
    free(sp);
    dx_leave();
    return 1;
}

int64_t spl_dx3d_create_pipeline(int64_t dev_h, int64_t sp_h, int64_t vertex_layout_id,
                                 int64_t cull_mode, int64_t depth_mode,
                                 int64_t blend_mode, int64_t topology) {
    DxDeviceState *dev;
    Dx3dShaderPairState *sp;
    Dx3dPipelineState *pipe = NULL;
    D3D11_INPUT_ELEMENT_DESC elems[8];
    UINT nelems = 0;
    D3D11_RASTERIZER_DESC rdesc;
    D3D11_DEPTH_STENCIL_DESC dsdesc;
    D3D11_BLEND_DESC bdesc;
    HRESULT hr;
    int64_t handle;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    sp = (Dx3dShaderPairState *)dx_handle_get_locked(sp_h, DX_HANDLE_3D_SHADER_PAIR);
    if (!dev || !dev->device || !sp || !sp->vs || !sp->vs_bc) { dx_leave(); return 0; }

    pipe = (Dx3dPipelineState *)calloc(1, sizeof(Dx3dPipelineState));
    if (!pipe) { dx_leave(); return 0; }
    pipe->dev_handle = dev_h;
    pipe->vs = sp->vs;
    pipe->ps = sp->ps;
    ID3D11VertexShader_AddRef(pipe->vs);
    if (pipe->ps) ID3D11PixelShader_AddRef(pipe->ps);

    memset(elems, 0, sizeof(elems));
    if (vertex_layout_id == SPL_DX3D_LAYOUT_POS3) {
        elems[0] = (D3D11_INPUT_ELEMENT_DESC){ "POSITION", 0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 0, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        nelems = 1;
    } else if (vertex_layout_id == SPL_DX3D_LAYOUT_POS3_COLOR4) {
        elems[0] = (D3D11_INPUT_ELEMENT_DESC){ "POSITION", 0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 0, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[1] = (D3D11_INPUT_ELEMENT_DESC){ "COLOR",    0, DXGI_FORMAT_R32G32B32A32_FLOAT, 0, 12, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        nelems = 2;
    } else if (vertex_layout_id == SPL_DX3D_LAYOUT_POS3_NORM3_UV2) {
        elems[0] = (D3D11_INPUT_ELEMENT_DESC){ "POSITION", 0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 0, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[1] = (D3D11_INPUT_ELEMENT_DESC){ "NORMAL",   0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 12, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[2] = (D3D11_INPUT_ELEMENT_DESC){ "TEXCOORD", 0, DXGI_FORMAT_R32G32_FLOAT,    0, 24, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        nelems = 3;
    } else if (vertex_layout_id == SPL_DX3D_LAYOUT_POS3_NORM3_UV2_TAN4) {
        elems[0] = (D3D11_INPUT_ELEMENT_DESC){ "POSITION", 0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 0, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[1] = (D3D11_INPUT_ELEMENT_DESC){ "NORMAL",   0, DXGI_FORMAT_R32G32B32_FLOAT, 0, 12, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[2] = (D3D11_INPUT_ELEMENT_DESC){ "TEXCOORD", 0, DXGI_FORMAT_R32G32_FLOAT,    0, 24, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[3] = (D3D11_INPUT_ELEMENT_DESC){ "TANGENT",  0, DXGI_FORMAT_R32G32B32A32_FLOAT, 0, 32, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        nelems = 4;
    } else if (vertex_layout_id == SPL_DX3D_LAYOUT_POS3_NORM3_UV2_INST) {
        elems[0] = (D3D11_INPUT_ELEMENT_DESC){ "POSITION", 0, DXGI_FORMAT_R32G32B32_FLOAT,    0, 0,  D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[1] = (D3D11_INPUT_ELEMENT_DESC){ "NORMAL",   0, DXGI_FORMAT_R32G32B32_FLOAT,    0, 12, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[2] = (D3D11_INPUT_ELEMENT_DESC){ "TEXCOORD", 0, DXGI_FORMAT_R32G32_FLOAT,       0, 24, D3D11_INPUT_PER_VERTEX_DATA, 0 };
        elems[3] = (D3D11_INPUT_ELEMENT_DESC){ "WORLD",    0, DXGI_FORMAT_R32G32B32A32_FLOAT, 1, 0,  D3D11_INPUT_PER_INSTANCE_DATA, 1 };
        elems[4] = (D3D11_INPUT_ELEMENT_DESC){ "WORLD",    1, DXGI_FORMAT_R32G32B32A32_FLOAT, 1, 16, D3D11_INPUT_PER_INSTANCE_DATA, 1 };
        elems[5] = (D3D11_INPUT_ELEMENT_DESC){ "WORLD",    2, DXGI_FORMAT_R32G32B32A32_FLOAT, 1, 32, D3D11_INPUT_PER_INSTANCE_DATA, 1 };
        elems[6] = (D3D11_INPUT_ELEMENT_DESC){ "WORLD",    3, DXGI_FORMAT_R32G32B32A32_FLOAT, 1, 48, D3D11_INPUT_PER_INSTANCE_DATA, 1 };
        nelems = 7;
    }

    if (nelems > 0) {
        hr = ID3D11Device_CreateInputLayout(dev->device, elems, nelems, sp->vs_bc, sp->vs_bc_len, &pipe->il);
        if (FAILED(hr) || !pipe->il) {
            dx_set_error("dx3d CreateInputLayout failed: 0x%08lx", (unsigned long)hr);
            goto fail;
        }
    }

    memset(&rdesc, 0, sizeof(rdesc));
    rdesc.FillMode = D3D11_FILL_SOLID;
    rdesc.CullMode = (cull_mode == SPL_DX3D_CULL_NONE) ? D3D11_CULL_NONE
                   : (cull_mode == SPL_DX3D_CULL_FRONT) ? D3D11_CULL_FRONT : D3D11_CULL_BACK;
    rdesc.DepthClipEnable = TRUE;
    rdesc.ScissorEnable = TRUE;
    hr = ID3D11Device_CreateRasterizerState(dev->device, &rdesc, &pipe->rs);
    if (FAILED(hr)) goto fail;

    memset(&dsdesc, 0, sizeof(dsdesc));
    if (depth_mode != SPL_DX3D_DEPTH_OFF) {
        dsdesc.DepthEnable = TRUE;
        dsdesc.DepthWriteMask = (depth_mode == SPL_DX3D_DEPTH_LESS_WRITE || depth_mode == SPL_DX3D_DEPTH_LESSEQUAL_WRITE)
            ? D3D11_DEPTH_WRITE_MASK_ALL : D3D11_DEPTH_WRITE_MASK_ZERO;
        dsdesc.DepthFunc = (depth_mode == SPL_DX3D_DEPTH_LESS_WRITE) ? D3D11_COMPARISON_LESS
                         : (depth_mode == SPL_DX3D_DEPTH_ALWAYS_NOWRITE) ? D3D11_COMPARISON_ALWAYS
                         : D3D11_COMPARISON_LESS_EQUAL;
    }
    hr = ID3D11Device_CreateDepthStencilState(dev->device, &dsdesc, &pipe->dss);
    if (FAILED(hr)) goto fail;

    memset(&bdesc, 0, sizeof(bdesc));
    bdesc.RenderTarget[0].RenderTargetWriteMask = D3D11_COLOR_WRITE_ENABLE_ALL;
    if (blend_mode == SPL_DX3D_BLEND_ALPHA) {
        bdesc.RenderTarget[0].BlendEnable = TRUE;
        bdesc.RenderTarget[0].SrcBlend = D3D11_BLEND_SRC_ALPHA;
        bdesc.RenderTarget[0].DestBlend = D3D11_BLEND_INV_SRC_ALPHA;
        bdesc.RenderTarget[0].BlendOp = D3D11_BLEND_OP_ADD;
        bdesc.RenderTarget[0].SrcBlendAlpha = D3D11_BLEND_ONE;
        bdesc.RenderTarget[0].DestBlendAlpha = D3D11_BLEND_INV_SRC_ALPHA;
        bdesc.RenderTarget[0].BlendOpAlpha = D3D11_BLEND_OP_ADD;
    } else if (blend_mode == SPL_DX3D_BLEND_ADDITIVE) {
        bdesc.RenderTarget[0].BlendEnable = TRUE;
        bdesc.RenderTarget[0].SrcBlend = D3D11_BLEND_ONE;
        bdesc.RenderTarget[0].DestBlend = D3D11_BLEND_ONE;
        bdesc.RenderTarget[0].BlendOp = D3D11_BLEND_OP_ADD;
        bdesc.RenderTarget[0].SrcBlendAlpha = D3D11_BLEND_ONE;
        bdesc.RenderTarget[0].DestBlendAlpha = D3D11_BLEND_ONE;
        bdesc.RenderTarget[0].BlendOpAlpha = D3D11_BLEND_OP_ADD;
    }
    hr = ID3D11Device_CreateBlendState(dev->device, &bdesc, &pipe->bs);
    if (FAILED(hr)) goto fail;

    pipe->topo = (topology == SPL_DX3D_TOPO_TRIANGLE_STRIP) ? D3D11_PRIMITIVE_TOPOLOGY_TRIANGLESTRIP
               : (topology == SPL_DX3D_TOPO_LINE_LIST) ? D3D11_PRIMITIVE_TOPOLOGY_LINELIST
               : (topology == SPL_DX3D_TOPO_POINT_LIST) ? D3D11_PRIMITIVE_TOPOLOGY_POINTLIST
               : D3D11_PRIMITIVE_TOPOLOGY_TRIANGLELIST;

    handle = dx_handle_alloc_locked(DX_HANDLE_3D_PIPELINE, pipe);
    if (handle <= 0) goto fail;
    dx_leave();
    return handle;

fail:
    if (pipe->bs) ID3D11BlendState_Release(pipe->bs);
    if (pipe->dss) ID3D11DepthStencilState_Release(pipe->dss);
    if (pipe->rs) ID3D11RasterizerState_Release(pipe->rs);
    if (pipe->il) ID3D11InputLayout_Release(pipe->il);
    if (pipe->ps) ID3D11PixelShader_Release(pipe->ps);
    if (pipe->vs) ID3D11VertexShader_Release(pipe->vs);
    free(pipe);
    dx_leave();
    return 0;
}

int64_t spl_dx3d_destroy_pipeline(int64_t pipe_h) {
    Dx3dPipelineState *pipe;
    if (!dx_enter()) return 0;
    pipe = (Dx3dPipelineState *)dx_handle_free_locked(pipe_h, DX_HANDLE_3D_PIPELINE);
    if (!pipe) { dx_leave(); return 0; }
    if (pipe->bs) ID3D11BlendState_Release(pipe->bs);
    if (pipe->dss) ID3D11DepthStencilState_Release(pipe->dss);
    if (pipe->rs) ID3D11RasterizerState_Release(pipe->rs);
    if (pipe->il) ID3D11InputLayout_Release(pipe->il);
    if (pipe->ps) ID3D11PixelShader_Release(pipe->ps);
    if (pipe->vs) ID3D11VertexShader_Release(pipe->vs);
    free(pipe);
    dx_leave();
    return 1;
}

int64_t spl_dx3d_create_render_target(int64_t dev_h, int64_t color_tex_h, int64_t depth_tex_h) {
    DxDeviceState *dev;
    Dx3dTextureState *ctex = NULL;
    Dx3dTextureState *dtex = NULL;
    Dx3dRenderTargetState *rt;
    int64_t handle;

    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->device) { dx_leave(); return 0; }
    if (color_tex_h != 0) {
        ctex = (Dx3dTextureState *)dx_handle_get_locked(color_tex_h, DX_HANDLE_3D_TEXTURE);
        if (!ctex || !ctex->rtv) { dx_leave(); return 0; }
    }
    if (depth_tex_h != 0) {
        dtex = (Dx3dTextureState *)dx_handle_get_locked(depth_tex_h, DX_HANDLE_3D_TEXTURE);
        if (!dtex || !dtex->dsv) { dx_leave(); return 0; }
    }
    if (!ctex && !dtex) { dx_leave(); return 0; }

    rt = (Dx3dRenderTargetState *)calloc(1, sizeof(Dx3dRenderTargetState));
    if (!rt) { dx_leave(); return 0; }
    rt->dev_handle = dev_h;
    if (ctex && ctex->rtv) {
        ID3D11RenderTargetView_AddRef(ctex->rtv);
        rt->rtv = ctex->rtv;
        rt->w = ctex->w;
        rt->h = ctex->h;
    }
    if (dtex && dtex->dsv) {
        ID3D11DepthStencilView_AddRef(dtex->dsv);
        rt->dsv = dtex->dsv;
        if (rt->w == 0) { rt->w = dtex->w; rt->h = dtex->h; }
    }

    handle = dx_handle_alloc_locked(DX_HANDLE_3D_RT, rt);
    if (handle <= 0) {
        if (rt->dsv) ID3D11DepthStencilView_Release(rt->dsv);
        if (rt->rtv) ID3D11RenderTargetView_Release(rt->rtv);
        free(rt);
        dx_leave();
        return 0;
    }
    dx_leave();
    return handle;
}

int64_t spl_dx3d_destroy_render_target(int64_t rt_h) {
    Dx3dRenderTargetState *rt;
    if (!dx_enter()) return 0;
    rt = (Dx3dRenderTargetState *)dx_handle_free_locked(rt_h, DX_HANDLE_3D_RT);
    if (!rt) { dx_leave(); return 0; }
    if (rt->dsv) ID3D11DepthStencilView_Release(rt->dsv);
    if (rt->rtv) ID3D11RenderTargetView_Release(rt->rtv);
    free(rt);
    dx_leave();
    return 1;
}

static void dx3d_unbind_gfx_resources(ID3D11DeviceContext *ctx) {
    ID3D11RenderTargetView *null_rtv[1] = { NULL };
    ID3D11ShaderResourceView *null_srvs[8] = { NULL };
    ID3D11DeviceContext_OMSetRenderTargets(ctx, 1, null_rtv, NULL);
    ID3D11DeviceContext_PSSetShaderResources(ctx, 0, 8, null_srvs);
    ID3D11DeviceContext_VSSetShaderResources(ctx, 0, 8, null_srvs);
}

int64_t spl_dx3d_execute_command_stream(int64_t dev_h, int64_t cmds_ptr, int64_t word_count) {
    DxDeviceState *dev;
    const uint32_t *cmds;
    int64_t pos = 0;
    int64_t ops = 0;

    if (word_count < 0) return -1;
    if (word_count == 0) return 0;
    if (cmds_ptr == 0) return -1;
    if (!dx_enter()) return -1;

    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    if (!dev || !dev->context) { dx_leave(); return -1; }
    cmds = (const uint32_t *)(uintptr_t)cmds_ptr;

    while (pos < word_count) {
        uint32_t op = cmds[pos];
        switch (op) {
            case SPL_DX3D_OP_BEGIN_PASS: {
                if (word_count - pos < 9) { dx_leave(); return -1; }
                int64_t rt_h = dx3d_pack_i64(cmds[pos + 1], cmds[pos + 2]);
                uint32_t clear_flags = cmds[pos + 3];
                Dx3dRenderTargetState *rt = (Dx3dRenderTargetState *)dx_handle_get_locked(rt_h, DX_HANDLE_3D_RT);
                if (!rt) { dx_set_error("dx3d BEGIN_PASS invalid rt"); dx_leave(); return -1; }
                dx3d_unbind_gfx_resources(dev->context);
                ID3D11RenderTargetView *rtv = rt->rtv;
                ID3D11DeviceContext_OMSetRenderTargets(dev->context, rtv ? 1u : 0u, rtv ? &rtv : NULL, rt->dsv);
                if ((clear_flags & 1u) && rt->rtv) {
                    float col[4] = {
                        dx3d_bits_f32(cmds[pos + 4]), dx3d_bits_f32(cmds[pos + 5]),
                        dx3d_bits_f32(cmds[pos + 6]), dx3d_bits_f32(cmds[pos + 7])
                    };
                    ID3D11DeviceContext_ClearRenderTargetView(dev->context, rt->rtv, col);
                }
                if ((clear_flags & 2u) && rt->dsv) {
                    float dval = dx3d_bits_f32(cmds[pos + 8]);
                    ID3D11DeviceContext_ClearDepthStencilView(dev->context, rt->dsv, D3D11_CLEAR_DEPTH | D3D11_CLEAR_STENCIL, dval, 0);
                }
                if (rt->w > 0 && rt->h > 0) {
                    D3D11_VIEWPORT vp = { 0.0f, 0.0f, (FLOAT)rt->w, (FLOAT)rt->h, 0.0f, 1.0f };
                    D3D11_RECT sc = { 0, 0, (LONG)rt->w, (LONG)rt->h };
                    ID3D11DeviceContext_RSSetViewports(dev->context, 1, &vp);
                    ID3D11DeviceContext_RSSetScissorRects(dev->context, 1, &sc);
                }
                pos += 9;
                break;
            }
            case SPL_DX3D_OP_END_PASS: {
                dx3d_unbind_gfx_resources(dev->context);
                pos += 1;
                break;
            }
            case SPL_DX3D_OP_SET_VIEWPORT: {
                D3D11_VIEWPORT vp;
                if (word_count - pos < 7) { dx_leave(); return -1; }
                vp.TopLeftX = dx3d_bits_f32(cmds[pos + 1]);
                vp.TopLeftY = dx3d_bits_f32(cmds[pos + 2]);
                vp.Width    = dx3d_bits_f32(cmds[pos + 3]);
                vp.Height   = dx3d_bits_f32(cmds[pos + 4]);
                vp.MinDepth = dx3d_bits_f32(cmds[pos + 5]);
                vp.MaxDepth = dx3d_bits_f32(cmds[pos + 6]);
                ID3D11DeviceContext_RSSetViewports(dev->context, 1, &vp);
                pos += 7;
                break;
            }
            case SPL_DX3D_OP_SET_SCISSOR: {
                D3D11_RECT rc;
                if (word_count - pos < 5) { dx_leave(); return -1; }
                rc.left   = (LONG)(int32_t)cmds[pos + 1];
                rc.top    = (LONG)(int32_t)cmds[pos + 2];
                rc.right  = (LONG)(int32_t)cmds[pos + 3];
                rc.bottom = (LONG)(int32_t)cmds[pos + 4];
                ID3D11DeviceContext_RSSetScissorRects(dev->context, 1, &rc);
                pos += 5;
                break;
            }
            case SPL_DX3D_OP_SET_PIPELINE: {
                if (word_count - pos < 3) { dx_leave(); return -1; }
                int64_t ph = dx3d_pack_i64(cmds[pos + 1], cmds[pos + 2]);
                Dx3dPipelineState *pipe = (Dx3dPipelineState *)dx_handle_get_locked(ph, DX_HANDLE_3D_PIPELINE);
                if (!pipe) { dx_set_error("dx3d SET_PIPELINE invalid pipe"); dx_leave(); return -1; }
                ID3D11DeviceContext_IASetInputLayout(dev->context, pipe->il);
                ID3D11DeviceContext_IASetPrimitiveTopology(dev->context, pipe->topo);
                ID3D11DeviceContext_VSSetShader(dev->context, pipe->vs, NULL, 0);
                ID3D11DeviceContext_PSSetShader(dev->context, pipe->ps, NULL, 0);
                ID3D11DeviceContext_RSSetState(dev->context, pipe->rs);
                ID3D11DeviceContext_OMSetDepthStencilState(dev->context, pipe->dss, 0);
                ID3D11DeviceContext_OMSetBlendState(dev->context, pipe->bs, NULL, 0xFFFFFFFFu);
                pos += 3;
                break;
            }
            case SPL_DX3D_OP_BIND_VB: {
                if (word_count - pos < 6) { dx_leave(); return -1; }
                UINT slot = cmds[pos + 1];
                int64_t bh = dx3d_pack_i64(cmds[pos + 2], cmds[pos + 3]);
                UINT stride = cmds[pos + 4];
                UINT off = cmds[pos + 5];
                Dx3dBufferState *b = (bh != 0) ? (Dx3dBufferState *)dx_handle_get_locked(bh, DX_HANDLE_3D_BUFFER) : NULL;
                ID3D11Buffer *vb = b ? b->buf : NULL;
                ID3D11DeviceContext_IASetVertexBuffers(dev->context, slot, 1, &vb, &stride, &off);
                pos += 6;
                break;
            }
            case SPL_DX3D_OP_BIND_IB: {
                if (word_count - pos < 5) { dx_leave(); return -1; }
                int64_t bh = dx3d_pack_i64(cmds[pos + 1], cmds[pos + 2]);
                DXGI_FORMAT fmt = (cmds[pos + 3] == 1u) ? DXGI_FORMAT_R16_UINT : DXGI_FORMAT_R32_UINT;
                UINT off = cmds[pos + 4];
                Dx3dBufferState *b = (bh != 0) ? (Dx3dBufferState *)dx_handle_get_locked(bh, DX_HANDLE_3D_BUFFER) : NULL;
                ID3D11DeviceContext_IASetIndexBuffer(dev->context, b ? b->buf : NULL, fmt, off);
                pos += 5;
                break;
            }
            case SPL_DX3D_OP_BIND_CB: {
                if (word_count - pos < 5) { dx_leave(); return -1; }
                uint32_t stage = cmds[pos + 1];
                UINT slot = cmds[pos + 2];
                int64_t bh = dx3d_pack_i64(cmds[pos + 3], cmds[pos + 4]);
                Dx3dBufferState *b = (bh != 0) ? (Dx3dBufferState *)dx_handle_get_locked(bh, DX_HANDLE_3D_BUFFER) : NULL;
                ID3D11Buffer *cb = b ? b->buf : NULL;
                if (stage == 0u || stage == 3u) ID3D11DeviceContext_VSSetConstantBuffers(dev->context, slot, 1, &cb);
                if (stage == 1u || stage == 3u) ID3D11DeviceContext_PSSetConstantBuffers(dev->context, slot, 1, &cb);
                if (stage == 2u) ID3D11DeviceContext_CSSetConstantBuffers(dev->context, slot, 1, &cb);
                pos += 5;
                break;
            }
            case SPL_DX3D_OP_BIND_SRV: {
                if (word_count - pos < 5) { dx_leave(); return -1; }
                uint32_t stage = cmds[pos + 1];
                UINT slot = cmds[pos + 2];
                int64_t rh = dx3d_pack_i64(cmds[pos + 3], cmds[pos + 4]);
                ID3D11ShaderResourceView *srv = NULL;
                if (rh != 0) {
                    Dx3dTextureState *t = (Dx3dTextureState *)dx_handle_get_locked(rh, DX_HANDLE_3D_TEXTURE);
                    if (t) srv = t->srv;
                    else {
                        Dx3dBufferState *b3 = (Dx3dBufferState *)dx_handle_get_locked(rh, DX_HANDLE_3D_BUFFER);
                        if (b3) srv = b3->srv;
                        else {
                            DxBufferState *b2 = (DxBufferState *)dx_handle_get_locked(rh, DX_HANDLE_BUFFER);
                            if (b2) srv = b2->srv;
                        }
                    }
                }
                if (stage == 0u) ID3D11DeviceContext_VSSetShaderResources(dev->context, slot, 1, &srv);
                else if (stage == 2u) ID3D11DeviceContext_CSSetShaderResources(dev->context, slot, 1, &srv);
                else ID3D11DeviceContext_PSSetShaderResources(dev->context, slot, 1, &srv);
                pos += 5;
                break;
            }
            case SPL_DX3D_OP_BIND_SAMPLER: {
                if (word_count - pos < 5) { dx_leave(); return -1; }
                uint32_t stage = cmds[pos + 1];
                UINT slot = cmds[pos + 2];
                int64_t sh = dx3d_pack_i64(cmds[pos + 3], cmds[pos + 4]);
                Dx3dSamplerState *s = (sh != 0) ? (Dx3dSamplerState *)dx_handle_get_locked(sh, DX_HANDLE_3D_SAMPLER) : NULL;
                ID3D11SamplerState *samp = s ? s->sampler : NULL;
                if (stage == 0u) ID3D11DeviceContext_VSSetSamplers(dev->context, slot, 1, &samp);
                else if (stage == 2u) ID3D11DeviceContext_CSSetSamplers(dev->context, slot, 1, &samp);
                else ID3D11DeviceContext_PSSetSamplers(dev->context, slot, 1, &samp);
                pos += 5;
                break;
            }
            case SPL_DX3D_OP_DRAW: {
                if (word_count - pos < 3) { dx_leave(); return -1; }
                ID3D11DeviceContext_Draw(dev->context, cmds[pos + 1], cmds[pos + 2]);
                pos += 3;
                break;
            }
            case SPL_DX3D_OP_DRAW_INDEXED: {
                if (word_count - pos < 4) { dx_leave(); return -1; }
                ID3D11DeviceContext_DrawIndexed(dev->context, cmds[pos + 1], cmds[pos + 2], (INT)(int32_t)cmds[pos + 3]);
                pos += 4;
                break;
            }
            case SPL_DX3D_OP_DRAW_INDEXED_INSTANCED: {
                if (word_count - pos < 6) { dx_leave(); return -1; }
                ID3D11DeviceContext_DrawIndexedInstanced(
                    dev->context, cmds[pos + 1], cmds[pos + 2], cmds[pos + 3],
                    (INT)(int32_t)cmds[pos + 4], cmds[pos + 5]);
                pos += 6;
                break;
            }
            case SPL_DX3D_OP_DISPATCH_CS: {
                if (word_count - pos < 6) { dx_leave(); return -1; }
                int64_t ch = dx3d_pack_i64(cmds[pos + 1], cmds[pos + 2]);
                DxComputeShaderState *cs = (DxComputeShaderState *)dx_handle_get_locked(ch, DX_HANDLE_CS);
                if (!cs || !cs->cs) { dx_leave(); return -1; }
                ID3D11DeviceContext_CSSetShader(dev->context, cs->cs, NULL, 0);
                ID3D11DeviceContext_Dispatch(dev->context, cmds[pos + 3], cmds[pos + 4], cmds[pos + 5]);
                pos += 6;
                break;
            }
            default:
                dx_set_error("dx3d unknown opcode %u at word %lld", op, (long long)pos);
                dx_leave();
                return -1;
        }
        ops++;
    }
    dx_leave();
    return ops;
}

int64_t spl_dx3d_readback_texture(int64_t dev_h, int64_t tex_h, int64_t dst_ptr, int64_t dst_bytes) {
    DxDeviceState *dev;
    Dx3dTextureState *tex;
    D3D11_TEXTURE2D_DESC sdesc;
    ID3D11Texture2D *staging = NULL;
    D3D11_MAPPED_SUBRESOURCE mapped;
    uint32_t bpp, row_bytes, row;
    HRESULT hr;

    if (dst_ptr == 0 || dst_bytes <= 0) return 0;
    if (!dx_enter()) return 0;
    dev = (DxDeviceState *)dx_handle_get_locked(dev_h, DX_HANDLE_DEVICE);
    tex = (Dx3dTextureState *)dx_handle_get_locked(tex_h, DX_HANDLE_3D_TEXTURE);
    if (!dev || !dev->device || !dev->context || !tex || !tex->tex) { dx_leave(); return 0; }

    bpp = dx3d_fmt_bpp(tex->fmt);
    row_bytes = tex->w * bpp;
    if ((uint64_t)row_bytes * (uint64_t)tex->h > (uint64_t)dst_bytes) {
        dx_set_error("dx3d_readback_texture: destination buffer too small");
        dx_leave();
        return 0;
    }

    memset(&sdesc, 0, sizeof(sdesc));
    sdesc.Width = tex->w;
    sdesc.Height = tex->h;
    sdesc.MipLevels = 1;
    sdesc.ArraySize = 1;
    sdesc.Format = tex->dxgi_fmt;
    sdesc.SampleDesc.Count = 1;
    sdesc.Usage = D3D11_USAGE_STAGING;
    sdesc.CPUAccessFlags = D3D11_CPU_ACCESS_READ;

    hr = ID3D11Device_CreateTexture2D(dev->device, &sdesc, NULL, &staging);
    if (FAILED(hr) || !staging) { dx_leave(); return 0; }

    ID3D11DeviceContext_CopySubresourceRegion(dev->context, (ID3D11Resource *)staging, 0, 0, 0, 0,
                                             (ID3D11Resource *)tex->tex, 0, NULL);
    memset(&mapped, 0, sizeof(mapped));
    hr = ID3D11DeviceContext_Map(dev->context, (ID3D11Resource *)staging, 0, D3D11_MAP_READ, 0, &mapped);
    if (FAILED(hr) || !mapped.pData) {
        ID3D11Texture2D_Release(staging);
        dx_leave();
        return 0;
    }
    for (row = 0; row < tex->h; row++) {
        memcpy((uint8_t *)(uintptr_t)dst_ptr + (size_t)row * row_bytes,
               (const uint8_t *)mapped.pData + (size_t)row * mapped.RowPitch,
               row_bytes);
    }
    ID3D11DeviceContext_Unmap(dev->context, (ID3D11Resource *)staging, 0);
    ID3D11Texture2D_Release(staging);
    dx_leave();
    return 1;
}

int64_t spl_dx3d_present_texture(int64_t sc_h, int64_t tex_h, int64_t vsync) {
    DxSwapchainState *sc;
    Dx3dTextureState *tex;
    ID3D11Texture2D *backbuf = NULL;
    HRESULT hr;

    if (!dx_enter()) return 0;
    sc = (DxSwapchainState *)dx_handle_get_locked(sc_h, DX_HANDLE_SWAPCHAIN);
    tex = (Dx3dTextureState *)dx_handle_get_locked(tex_h, DX_HANDLE_3D_TEXTURE);
    if (!sc || !sc->swapchain || !sc->context || !tex || !tex->tex) {
        dx_leave();
        return 0;
    }
    if (tex->dxgi_fmt != DXGI_FORMAT_B8G8R8A8_UNORM) {
        dx_set_error("spl_dx3d_present_texture requires BGRA8_UNORM");
        dx_leave();
        return 0;
    }
    hr = IDXGISwapChain_GetBuffer(sc->swapchain, 0, &IID_ID3D11Texture2D, (void **)&backbuf);
    if (FAILED(hr) || !backbuf) { dx_leave(); return 0; }
    if (tex->w == sc->w && tex->h == sc->h) {
        ID3D11DeviceContext_CopyResource(sc->context, (ID3D11Resource *)backbuf, (ID3D11Resource *)tex->tex);
    } else {
        D3D11_BOX src_box = {
            0, 0, 0,
            (tex->w < sc->w) ? tex->w : sc->w,
            (tex->h < sc->h) ? tex->h : sc->h,
            1
        };
        ID3D11DeviceContext_CopySubresourceRegion(
            sc->context, (ID3D11Resource *)backbuf, 0, 0, 0, 0,
            (ID3D11Resource *)tex->tex, 0, &src_box);
    }
    ID3D11Texture2D_Release(backbuf);
    hr = IDXGISwapChain_Present(sc->swapchain, vsync ? 1u : 0u, 0u);
    dx_leave();
    return SUCCEEDED(hr) ? 1 : 0;
}

/* --------------------------------------------------------------------------
 * SimpleGpuProviderAbiV1 Exports
 * -------------------------------------------------------------------------- */

#define DX_PROVIDER_ID UINT64_C(0x53504C4458313156) /* "SPLDX11V" */

typedef struct DxProviderSession {
    int64_t dev_h;
    uint64_t device_ordinal;
} DxProviderSession;

typedef struct DxProviderCompletion {
    int64_t dev_h;
    SimpleGpuHandleV1 resource_h;
    uint64_t correlation_id;
    uint64_t device_ordinal;
    uint64_t checksum;
    uint64_t elapsed_ns;
    int64_t sub_h;
    int waited;
} DxProviderCompletion;

static uint64_t dx_fnv1a64_raw(const uint8_t *p, size_t n) {
    uint64_t h = UINT64_C(14695981039346656037);
    size_t i;
    for (i = 0; i < n; i++) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static int64_t dx_qpc_now_ns(void) {
    LARGE_INTEGER freq, ctr;
    if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0) return 1000;
    QueryPerformanceCounter(&ctr);
    return (int64_t)(((double)ctr.QuadPart * 1000000000.0) / (double)freq.QuadPart);
}

static int64_t dx_provider_op_noop(void) { return SIMPLE_GPU_STATUS_OK; }
static const SimpleGpuOperationV1 g_dx_provider_ops[SIMPLE_GPU_OP_COUNT] = { dx_provider_op_noop };

static SimpleGpuStatusV1 dx_provider_shutdown(void) { return SIMPLE_GPU_STATUS_OK; }

static SimpleGpuStatusV1 dx_provider_session_open(uint64_t device_ordinal, uint64_t flags,
                                                SimpleGpuHandleV1 *out_sess) {
    int64_t dev_h;
    DxProviderSession *ps;
    (void)flags;
    if (!out_sess) return SIMPLE_GPU_STATUS_INVALID;
    *out_sess = 0;
    if (spl_dx_init() != 1 || spl_dx_is_available() != 1) return SIMPLE_GPU_STATUS_UNAVAILABLE;
    dev_h = spl_dx_create_device((int64_t)device_ordinal);
    if (dev_h <= 0) return SIMPLE_GPU_STATUS_REJECTED;
    ps = (DxProviderSession *)calloc(1, sizeof(DxProviderSession));
    if (!ps) { spl_dx_destroy_device(dev_h); return SIMPLE_GPU_STATUS_REJECTED; }
    ps->dev_h = dev_h;
    ps->device_ordinal = device_ordinal;
    *out_sess = (SimpleGpuHandleV1)(uintptr_t)ps;
    return SIMPLE_GPU_STATUS_OK;
}

static SimpleGpuStatusV1 dx_provider_session_close(SimpleGpuHandleV1 sess) {
    DxProviderSession *ps = (DxProviderSession *)(uintptr_t)sess;
    if (!ps) return SIMPLE_GPU_STATUS_INVALID;
    spl_dx_wait_idle(ps->dev_h);
    spl_dx_destroy_device(ps->dev_h);
    free(ps);
    return SIMPLE_GPU_STATUS_OK;
}

static SimpleGpuStatusV1 dx_provider_resource_alloc(SimpleGpuHandleV1 sess,
                                                  const SimpleGpuResourceDescV1 *desc,
                                                  SimpleGpuHandleV1 *out_res) {
    DxProviderSession *ps = (DxProviderSession *)(uintptr_t)sess;
    int64_t buf_h;
    if (!ps || !desc || !out_res || desc->struct_size < sizeof(*desc) || desc->size_bytes == 0) {
        return SIMPLE_GPU_STATUS_INVALID;
    }
    *out_res = 0;
    buf_h = spl_dx_alloc_rw_buffer(ps->dev_h, (int64_t)desc->size_bytes);
    if (buf_h <= 0) return SIMPLE_GPU_STATUS_REJECTED;
    *out_res = (SimpleGpuHandleV1)buf_h;
    return SIMPLE_GPU_STATUS_OK;
}

static SimpleGpuStatusV1 dx_provider_resource_release(SimpleGpuHandleV1 sess, SimpleGpuHandleV1 res) {
    (void)sess;
    if (res == 0) return SIMPLE_GPU_STATUS_INVALID;
    return spl_dx_free_buffer((int64_t)res) ? SIMPLE_GPU_STATUS_OK : SIMPLE_GPU_STATUS_INVALID;
}

static SimpleGpuStatusV1 dx_provider_submit(SimpleGpuHandleV1 sess,
                                          const SimpleGpuSubmitV1 *sub,
                                          SimpleGpuHandleV1 *out_comp) {
    DxProviderSession *ps = (DxProviderSession *)(uintptr_t)sess;
    DxProviderCompletion *comp;
    int64_t t0, t1, sub_h;
    if (!ps || !sub || !out_comp || sub->struct_size < sizeof(*sub) || sub->output_resource == 0) {
        return SIMPLE_GPU_STATUS_INVALID;
    }
    *out_comp = 0;
    comp = (DxProviderCompletion *)calloc(1, sizeof(DxProviderCompletion));
    if (!comp) return SIMPLE_GPU_STATUS_REJECTED;

    t0 = dx_qpc_now_ns();
    if (sub->data && sub->length > 0) {
        if (!spl_dx_upload_buffer(ps->dev_h, (int64_t)sub->output_resource,
                                  (int64_t)(uintptr_t)sub->data, (int64_t)sub->length)) {
            free(comp);
            return SIMPLE_GPU_STATUS_FAILED;
        }
        comp->checksum = dx_fnv1a64_raw(sub->data, (size_t)sub->length);
    } else {
        comp->checksum = dx_fnv1a64_raw(NULL, 0);
    }
    sub_h = spl_dx_submit_batch(ps->dev_h);
    if (sub_h <= 0) {
        free(comp);
        return SIMPLE_GPU_STATUS_FAILED;
    }
    t1 = dx_qpc_now_ns();
    comp->dev_h = ps->dev_h;
    comp->resource_h = sub->output_resource;
    comp->correlation_id = sub->correlation_id;
    comp->device_ordinal = ps->device_ordinal;
    comp->elapsed_ns = (t1 > t0) ? (uint64_t)(t1 - t0) : 1u;
    comp->sub_h = sub_h;
    comp->waited = 0;
    *out_comp = (SimpleGpuHandleV1)(uintptr_t)comp;
    return SIMPLE_GPU_STATUS_OK;
}

static SimpleGpuStatusV1 dx_provider_wait(SimpleGpuHandleV1 sess, SimpleGpuHandleV1 comp_h,
                                        uint64_t timeout_ns, SimpleGpuReceiptV1 *out_receipt) {
    DxProviderCompletion *comp = (DxProviderCompletion *)(uintptr_t)comp_h;
    SimpleGpuStatusV1 st = SIMPLE_GPU_STATUS_OK;
    (void)sess;
    if (!comp || !out_receipt || out_receipt->struct_size < sizeof(*out_receipt)) {
        return SIMPLE_GPU_STATUS_INVALID;
    }
    if (comp->sub_h > 0 && !comp->waited) {
        if (timeout_ns == UINT64_MAX) {
            int64_t wr = spl_dx_wait_submission(comp->sub_h);
            if (wr >= SPL_DX_SUBMISSION_GPU_FINISHED) {
                comp->waited = 1;
            } else {
                st = SIMPLE_GPU_STATUS_FAILED;
            }
        } else {
            int64_t now_ns = dx_qpc_now_ns();
            uint64_t start_u = (uint64_t)(now_ns > 0 ? now_ns : 0);
            for (;;) {
                int64_t p = spl_dx_poll_submission(comp->sub_h);
                if (p >= SPL_DX_SUBMISSION_GPU_FINISHED) {
                    comp->waited = 1;
                    break;
                }
                if (p < 0) {
                    st = SIMPLE_GPU_STATUS_FAILED;
                    break;
                }
                if (timeout_ns == 0) {
                    st = SIMPLE_GPU_STATUS_TIMEOUT;
                    break;
                }
                now_ns = dx_qpc_now_ns();
                if ((uint64_t)(now_ns > 0 ? now_ns : 0) - start_u >= timeout_ns) {
                    st = SIMPLE_GPU_STATUS_TIMEOUT;
                    break;
                }
                Sleep(0);
            }
        }
    }
    out_receipt->status = st;
    out_receipt->correlation_id = comp->correlation_id;
    out_receipt->provider_identity = DX_PROVIDER_ID;
    out_receipt->device_identity = comp->device_ordinal;
    out_receipt->resource = comp->resource_h;
    out_receipt->checksum = comp->checksum;
    out_receipt->device_elapsed_ns = comp->elapsed_ns ? comp->elapsed_ns : 1u;
    return st;
}

static SimpleGpuStatusV1 dx_provider_readback(SimpleGpuHandleV1 sess, SimpleGpuHandleV1 res_h,
                                            SimpleGpuBytesV1 *out_bytes) {
    DxProviderSession *ps = (DxProviderSession *)(uintptr_t)sess;
    if (!ps || res_h == 0 || !out_bytes || out_bytes->struct_size < sizeof(*out_bytes) ||
        !out_bytes->data || out_bytes->length == 0) {
        return SIMPLE_GPU_STATUS_INVALID;
    }
    if (!spl_dx_download_buffer(ps->dev_h, (int64_t)res_h,
                                (int64_t)(uintptr_t)out_bytes->data, (int64_t)out_bytes->length)) {
        return SIMPLE_GPU_STATUS_FAILED;
    }
    return SIMPLE_GPU_STATUS_OK;
}

static SimpleGpuStatusV1 dx_provider_completion_release(SimpleGpuHandleV1 sess, SimpleGpuHandleV1 comp_h) {
    DxProviderCompletion *comp = (DxProviderCompletion *)(uintptr_t)comp_h;
    (void)sess;
    if (!comp) return SIMPLE_GPU_STATUS_INVALID;
    if (comp->sub_h > 0 && !comp->waited) {
        spl_dx_wait_submission(comp->sub_h);
    }
    if (comp->sub_h > 0) {
        spl_dx_retire_submission(comp->sub_h);
    }
    free(comp);
    return SIMPLE_GPU_STATUS_OK;
}

static const SimpleGpuProviderAbiV1 g_dx_provider_abi_v1 = {
    sizeof(SimpleGpuProviderAbiV1),
    SIMPLE_GPU_PROVIDER_ABI_MAJOR,
    SIMPLE_GPU_PROVIDER_ABI_MINOR,
    SIMPLE_GPU_BACKEND_DIRECTX,
    SIMPLE_GPU_CAP_DEVICE_READBACK | SIMPLE_GPU_CAP_ASYNC_COMPLETION,
    DX_PROVIDER_ID,
    SIMPLE_GPU_OP_COUNT,
    0u,
    g_dx_provider_ops,
    dx_provider_shutdown,
    dx_provider_session_open,
    dx_provider_session_close,
    dx_provider_submit,
    dx_provider_wait,
    dx_provider_readback,
    dx_provider_resource_alloc,
    dx_provider_resource_release,
    dx_provider_completion_release
};

const SimpleGpuProviderAbiV1 *simple_gpu_provider_v1_entry(void) {
    return &g_dx_provider_abi_v1;
}

const SimpleGpuProviderAbiV1 *simple_gpu_provider_query_v1(void) {
    return &g_dx_provider_abi_v1;
}

int64_t rt_simple_gpu_provider_abi_version(void) {
    return SIMPLE_GPU_PROVIDER_ABI_MAJOR;
}

int64_t rt_simple_gpu_provider_backend_bits(void) {
    return SIMPLE_GPU_BACKEND_DIRECTX;
}

#endif /* SPL_DIRECTX_3D_IMPL_H */
